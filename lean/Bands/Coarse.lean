import Bands.Outside
import Access.Limit

/-! A displacement on a fine grid, seen on a coarse grid. The blocks of increments are independent of
what is known before them, and the marks are the changes of the prediction. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal
namespace Band
open Access (Input inputs before Schedule Rows probe)

variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- A block of increments is independent of what is known before it. -/
lemma cos_block (hS : Schedule J S) {i k : ℕ} (hik : i ≤ k) (hk : k ≤ J) {Z : Input 1 J → ℝ}
    (hZ : Measurable[before 1 J i] Z) (v : ℝ) :
    ∫ p, Real.cos (Z p + v * ∑ l ∈ Finset.Ico i k, incr J l p) ∂(inputs J S) =
      Real.exp (-(v ^ 2 * ∑ l ∈ Finset.Ico i k, (S (l + 1) 0 0 - S l 0 0)) / 2) *
        ∫ p, Real.cos (Z p) ∂(inputs J S) := by
  induction k, hik using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have hkJ : k < J := by omega
    have hm : Measurable[before 1 J k]
        fun p => Z p + v * ∑ l ∈ Finset.Ico i k, incr J l p := by
      refine (hZ.mono (Access.before_mono 1 J hik) le_rfl).add (Measurable.const_mul ?_ v)
      refine Finset.measurable_fun_sum _ fun l hl => ?_
      exact (increment_meas l).mono (Access.before_mono 1 J (Finset.mem_Ico.1 hl).2) le_rfl
    have h1 := fresh_of_bound ⟨k, hkJ⟩ hm Real.continuous_cos (K := 1)
      (fun x => by simpa using Real.abs_cos_le_one x) hS v
    have hs : 0 ≤ S (k + 1) 0 0 - S k 0 0 := by
      have := (hS.mono k hkJ).diag_nonneg (i := 0)
      rwa [Matrix.sub_apply] at this
    simp only [Matrix.sub_apply] at h1
    simp_rw [heat_cos (mul_nonneg (sq_nonneg v) hs)] at h1
    rw [integral_const_mul, ih (by omega), ← mul_assoc, ← Real.exp_add] at h1
    rw [Finset.sum_Ico_succ_top hik]
    have e : ∀ p, Z p + v * ∑ l ∈ Finset.Ico i (k + 1), incr J l p =
        Z p + v * ∑ l ∈ Finset.Ico i k, incr J l p + v * p.2 ⟨k, hkJ⟩ 0 := fun p => by
      rw [Finset.sum_Ico_succ_top hik, incr, dif_pos hkJ]; ring
    simp_rw [e]
    rw [h1]
    congr 2
    ring

/-- Pythagoras for predictions. -/
lemma pred_error {D : Input 1 J → Fin 1 → ℝ} (hD : MemLp D 2 (inputs J S)) (j : ℕ) :
    ∫ p, (D p 0 - pred J S D j p) ^ 2 ∂(inputs J S) =
      ∫ p, D p 0 ^ 2 ∂(inputs J S) - explained J S D j := by
  have d2 := coord_memLp hD
  have m2 := pred_memLp hD j
  have i1 : Integrable (fun p => D p 0 ^ 2) (inputs J S) := d2.integrable_sq
  have i2 : Integrable (fun p => 2 * (pred J S D j p * D p 0)) (inputs J S) :=
    (m2.integrable_mul d2).const_mul 2
  have i3 : Integrable (fun p => pred J S D j p ^ 2) (inputs J S) := m2.integrable_sq
  have i4 : Integrable (fun p => D p 0 ^ 2 - 2 * (pred J S D j p * D p 0)) (inputs J S) :=
    i1.sub i2
  have k1 : ∫ p, pred J S D j p * D p 0 ∂(inputs J S) = explained J S D j := by
    rw [← pull_pred hD le_rfl m2 (pred_meas j)]
    exact integral_congr_ae (Eventually.of_forall fun p => (sq _).symm)
  have k2 : ∀ p, (D p 0 - pred J S D j p) ^ 2 =
      D p 0 ^ 2 - 2 * (pred J S D j p * D p 0) + pred J S D j p ^ 2 := fun p => by ring
  simp_rw [k2]
  rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, k1]
  have k3 : ∫ p, pred J S D j p ^ 2 ∂(inputs J S) = explained J S D j := rfl
  rw [k3]; ring

lemma energy_le {D : Input 1 J → Fin 1 → ℝ} (hD : MemLp D 2 (inputs J S)) (j : ℕ) :
    explained J S D j ≤ ∫ p, D p 0 ^ 2 ∂(inputs J S) := by
  have h1 := pred_error hD j
  have h2 : 0 ≤ ∫ p, (D p 0 - pred J S D j p) ^ 2 ∂(inputs J S) :=
    integral_nonneg fun _ => sq_nonneg _
  linarith

/-! ### The coarse rows -/

/-- Coarse increments, with an empty last one. -/
def lump (m q : ℕ) (l : ℕ) (p : Input 1 J) : ℝ :=
  if l < m then ∑ i ∈ Finset.Ico (q * l) (q * (l + 1)), incr J i p else 0

/-- Changes of the prediction between coarse times. -/
def mark (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (D : Input 1 J → Fin 1 → ℝ) (q : ℕ) :
    ℕ → Input 1 J → ℝ
  | 0 => pred J S D 0
  | l + 1 => fun p => pred J S D (q * (l + 1)) p - pred J S D (q * l) p

lemma mark_sum (D : Input 1 J → Fin 1 → ℝ) (q l : ℕ) (p : Input 1 J) :
    ∑ i ∈ Finset.range (l + 1), mark S D q i p = pred J S D (q * l) p := by
  induction l with
  | zero => simp [mark]
  | succ l ih => rw [Finset.sum_range_succ, ih]; simp [mark]

lemma lump_sum (m q : ℕ) (p : Input 1 J) :
    ∑ l ∈ Finset.range m, lump m q l p = walk (q * m) p := by
  have h : ∀ k ≤ m, ∑ l ∈ Finset.range k, lump m q l p = walk (q * k) p := by
    intro k hk
    induction k with
    | zero => simp [walk]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih (by omega), lump, if_pos (by omega),
        ← walk_split (Nat.mul_le_mul_left q (Nat.le_succ k))]
  exact h m le_rfl

/-- One row on the coarse grid. -/
def coarse (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (D : Input 1 J → Fin 1 → ℝ) (m q : ℕ)
    (p : Input 1 J) : Rows 1 (m + 1) :=
  (fun l _ => lump m q l p, fun l _ => mark S D q l p)

section coarse
variable {D : Input 1 J → Fin 1 → ℝ} {m q : ℕ}

lemma lump_before (l : ℕ) : Measurable[before 1 J (q * (l + 1))] (lump (J := J) m q l) := by
  by_cases h : l < m
  · have e : (lump m q l : Input 1 J → ℝ) =
        fun p => ∑ i ∈ Finset.Ico (q * l) (q * (l + 1)), incr J i p := by
      funext p; simp [lump, h]
    rw [e]
    refine Finset.measurable_fun_sum _ fun i hi => ?_
    exact (increment_meas i).mono (Access.before_mono 1 J (Finset.mem_Ico.1 hi).2) le_rfl
  · have e : (lump m q l : Input 1 J → ℝ) = fun _ => 0 := by funext p; simp [lump, h]
    rw [e]; exact measurable_const

lemma mark_before (l : ℕ) : Measurable[before 1 J (q * l)] (mark S D q l) := by
  cases l with
  | zero => rw [mul_zero]; exact (pred_meas 0).measurable
  | succ l => exact (pred_meas _).measurable.sub ((pred_meas _).measurable.mono
      (Access.before_mono 1 J (Nat.mul_le_mul_left q (Nat.le_succ l))) le_rfl)

lemma coarse_meas : Measurable (coarse S D m q) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => ?_)
    (measurable_pi_iff.2 fun l => measurable_pi_iff.2 fun _ => ?_)
  · exact (lump_before _).mono (Access.before_le 1 J _) le_rfl
  · exact (mark_before _).mono (Access.before_le 1 J _) le_rfl

lemma lump_memLp (hS : Schedule J S) (l : ℕ) : MemLp (lump m q l) 2 (inputs J S) := by
  by_cases h : l < m
  · have e : (lump m q l : Input 1 J → ℝ) =
        fun p => ∑ i ∈ Finset.Ico (q * l) (q * (l + 1)), incr J i p := by
      funext p; simp [lump, h]
    rw [e]; exact memLp_finsetSum _ fun i _ => incr_memLp hS i
  · have e : (lump m q l : Input 1 J → ℝ) = fun _ => 0 := by funext p; simp [lump, h]
    rw [e]; exact MemLp.zero

lemma mark_memLp (hD : MemLp D 2 (inputs J S)) (l : ℕ) : MemLp (mark S D q l) 2 (inputs J S) := by
  cases l with
  | zero => exact pred_memLp hD 0
  | succ l => exact (pred_memLp hD _).sub (pred_memLp hD _)

lemma coarse_memLp (hS : Schedule J S) (hD : MemLp D 2 (inputs J S)) :
    MemLp (coarse S D m q) 2 (inputs J S) := by
  refine memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun l => memLp_pi_iff.2 fun _ => lump_memLp hS _,
    memLp_pi_iff.2 fun l => memLp_pi_iff.2 fun _ => mark_memLp hD _⟩

/-- Every trigonometric test of independence holds exactly. -/
lemma coarse_test (hS : Schedule J S) (hq : q * m ≤ J) {A : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    (hA : ∀ l < m, A (l + 1) 0 0 - A l 0 0 = S (q * (l + 1)) 0 0 - S (q * l) 0 0)
    (hA' : A (m + 1) = A m) (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin 1 → ℝ) (v : Fin 1 → ℝ)
    (θ : ℝ) :
    ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂((inputs J S).map (coarse S D m q)) =
      Real.exp (-(v ⬝ᵥ (A (j + 1) - A j) *ᵥ v) / 2) *
        ∫ x, Real.cos (θ + probe j s t x) ∂((inputs J S).map (coarse S D m q)) := by
  have hm := coarse_meas (S := S) (D := D) (m := m) (q := q)
  have c1 : Continuous fun x : Rows 1 (m + 1) => Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) := by
    unfold dotProduct; fun_prop
  have c2 : Continuous fun x : Rows 1 (m + 1) => Real.cos (θ + probe j s t x) := by fun_prop
  rw [integral_map hm.aemeasurable c1.aestronglyMeasurable,
    integral_map hm.aemeasurable c2.aestronglyMeasurable]
  -- the probe is known before the block
  have hZ : Measurable[before 1 J (q * j)] fun p => θ + probe j s t (coarse S D m q p) := by
    have h1 : ∀ i : Fin (m + 1), Measurable[before 1 J (q * j)]
        fun p => Access.cut j (coarse S D m q p).1 i 0 := by
      intro i
      by_cases h : i.1 < j.1
      · simp only [Access.cut, if_pos h, coarse]
        exact (lump_before _).mono (Access.before_mono 1 J (Nat.mul_le_mul_left q h)) le_rfl
      · simp only [Access.cut, if_neg h]; exact measurable_const
    have h2 : ∀ i : Fin (m + 1), Measurable[before 1 J (q * j)]
        fun p => Access.cut (j + 1) (coarse S D m q p).2 i 0 := by
      intro i
      by_cases h : i.1 < j.1 + 1
      · simp only [Access.cut, if_pos h, coarse]
        exact (mark_before _).mono (Access.before_mono 1 J (Nat.mul_le_mul_left q
          (Nat.lt_succ_iff.1 h))) le_rfl
      · simp only [Access.cut, if_neg h]; exact measurable_const
    simp only [probe, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    exact ((Finset.measurable_fun_sum _ fun i _ => (h1 i).const_mul _).add
      (Finset.measurable_fun_sum _ fun i _ => (h2 i).const_mul _)).const_add θ
  have hv : v ⬝ᵥ (A (j + 1) - A j) *ᵥ v = v 0 ^ 2 * (A (j + 1) 0 0 - A j 0 0) := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [hv]
  by_cases h : j.1 < m
  · have h3 := cos_block hS (Nat.mul_le_mul_left q (Nat.le_succ j.1))
      ((Nat.mul_le_mul_left q h).trans hq) hZ (v 0)
    have h4 : ∑ l ∈ Finset.Ico (q * j.1) (q * (j.1 + 1)), (S (l + 1) 0 0 - S l 0 0) =
        S (q * (j.1 + 1)) 0 0 - S (q * j.1) 0 0 :=
      Finset.sum_Ico_sub (fun l => S l 0 0) (Nat.mul_le_mul_left q (Nat.le_succ j.1))
    rw [h4, ← hA j h] at h3
    rw [← h3]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [coarse, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      lump, if_pos h]
    congr 1; ring
  · have hj : j.1 = m := by have := j.2; omega
    rw [hj, hA', sub_self, mul_zero, neg_zero, zero_div, Real.exp_zero, one_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [coarse, dotProduct, lump, hj]

lemma coarse_incr (p : Input 1 J) : Access.incr (coarse S D m q p) 0 = walk (q * m) p := by
  rw [Access.incr, Finset.sum_apply, ← lump_sum m q p, Finset.sum_range, Fin.sum_univ_castSucc]
  simp [coarse, lump]

lemma coarse_disp (p : Input 1 J) :
    Access.disp (coarse S D m q p) 0 = pred J S D (q * m) p := by
  rw [Access.disp, Finset.sum_apply, ← mark_sum, Finset.sum_range]
  rfl

lemma coarse_later {i : ℕ} (hi : i ≤ m) (p : Input 1 J) :
    (∑ l : Fin (m + 1), if i < l.1 then (coarse S D m q p).2 l else 0) 0 =
      pred J S D (q * m) p - pred J S D (q * i) p := by
  have e : ∀ l : Fin (m + 1), (if i < l.1 then (coarse S D m q p).2 l else 0) 0 =
      (fun l : ℕ => if i < l then mark S D q l p else 0) l := fun l => by
    by_cases h : i < l.1 <;> simp [h, coarse]
  rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => e l,
    ← Finset.sum_range fun l : ℕ => if i < l then mark S D q l p else 0, ← mark_sum D q m,
    ← mark_sum D q i, ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ m + 1 by omega),
    ← Finset.sum_range_add_sum_Ico (fun l => mark S D q l p) (show i + 1 ≤ m + 1 by omega),
    add_sub_cancel_left, Finset.sum_eq_zero fun l hl => if_neg (by
      have := Finset.mem_range.1 hl; omega), zero_add]
  exact Finset.sum_congr rfl fun l hl => if_pos (by have := (Finset.mem_Ico.1 hl).1; omega)

/-- A crude second moment bound. -/
lemma coarse_sq (hS : Schedule J S) (hD : MemLp D 2 (inputs J S)) (hq : q * m ≤ J)
    (hS1 : ∀ l < m, S (q * (l + 1)) 0 0 - S (q * l) 0 0 ≤ 1) {R : ℝ}
    (hR : ∫ p, D p 0 ^ 2 ∂(inputs J S) ≤ R) :
    ∫ p, ‖coarse S D m q p‖ ^ 2 ∂(inputs J S) ≤ (m + 1) * (1 + 4 * R) := by
  have hR0 : 0 ≤ R := (integral_nonneg fun _ => sq_nonneg _).trans hR
  have h1 : ∀ p, ‖coarse S D m q p‖ ^ 2 ≤
      ∑ l ∈ Finset.range (m + 1), (lump m q l p ^ 2 + mark S D q l p ^ 2) := by
    intro p
    set T := ∑ l ∈ Finset.range (m + 1), (lump m q l p ^ 2 + mark S D q l p ^ 2) with hT
    have h0 : ∀ l ∈ Finset.range (m + 1), 0 ≤ lump m q l p ^ 2 + mark S D q l p ^ 2 :=
      fun l _ => by positivity
    have hT0 : 0 ≤ T := Finset.sum_nonneg h0
    have hb : ‖coarse S D m q p‖ ≤ √T := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩
      all_goals
        refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l =>
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun _ => Real.abs_le_sqrt ?_
        have := Finset.single_le_sum h0 (Finset.mem_range.2 l.2)
        simp only [coarse]
        nlinarith [sq_nonneg (lump m q l p), sq_nonneg (mark S D q l p)]
    calc ‖coarse S D m q p‖ ^ 2 ≤ √T ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      _ = T := Real.sq_sqrt hT0
  have i1 : ∀ l, Integrable (fun p => lump m q l p ^ 2) (inputs J S) := fun l =>
    (lump_memLp hS l).integrable_sq
  have i2 : ∀ l, Integrable (fun p => mark S D q l p ^ 2) (inputs J S) := fun l =>
    (mark_memLp hD l).integrable_sq
  have h2 : ∀ l, ∫ p, lump m q l p ^ 2 ∂(inputs J S) ≤ 1 := by
    intro l
    by_cases h : l < m
    · simp only [lump, if_pos h]
      rw [incr_sq hS ((Nat.mul_le_mul_left q h).trans hq),
        Finset.sum_Ico_sub (fun l => S l 0 0) (Nat.mul_le_mul_left q (Nat.le_succ l))]
      exact hS1 l h
    · simp [lump, h]
  have h3 : ∀ l, ∫ p, mark S D q l p ^ 2 ∂(inputs J S) ≤ 4 * R := by
    intro l
    cases l with
    | zero => exact ((energy_le hD 0).trans hR).trans (by linarith)
    | succ l =>
      set M := pred J S D (q * (l + 1)) with hM
      set N := pred J S D (q * l) with hN
      have j1 : Integrable (fun p => 2 * M p ^ 2) (inputs J S) :=
        (pred_memLp hD _).integrable_sq.const_mul 2
      have j2 : Integrable (fun p => 2 * N p ^ 2) (inputs J S) :=
        (pred_memLp hD _).integrable_sq.const_mul 2
      have h4 := integral_mono (i2 (l + 1)) (j1.add j2) fun p => by
        simp only [mark, Pi.add_apply]; nlinarith [sq_nonneg (M p + N p)]
      refine h4.trans ?_
      change ∫ p, (2 * M p ^ 2 + 2 * N p ^ 2) ∂(inputs J S) ≤ _
      rw [integral_add j1 j2, integral_const_mul, integral_const_mul]
      have e1 := (energy_le hD (q * (l + 1))).trans hR
      have e2 := (energy_le hD (q * l)).trans hR
      unfold explained at e1 e2
      linarith
  calc _ ≤ ∫ p, ∑ l ∈ Finset.range (m + 1), (lump m q l p ^ 2 + mark S D q l p ^ 2)
        ∂(inputs J S) := integral_mono ((coarse_memLp hS hD).integrable_norm_pow two_ne_zero)
          (integrable_finsetSum _ fun l _ => (i1 l).add (i2 l)) h1
    _ = ∑ l ∈ Finset.range (m + 1), (∫ p, lump m q l p ^ 2 ∂(inputs J S) +
        ∫ p, mark S D q l p ^ 2 ∂(inputs J S)) := by
        have i3 : ∀ l ∈ Finset.range (m + 1), Integrable
            (fun p => lump m q l p ^ 2 + mark S D q l p ^ 2) (inputs J S) :=
          fun l _ => (i1 l).add (i2 l)
        rw [integral_finsetSum _ i3]
        exact Finset.sum_congr rfl fun l _ => integral_add (i1 l) (i2 l)
    _ ≤ ∑ l ∈ Finset.range (m + 1), (1 + 4 * R) :=
        Finset.sum_le_sum fun l _ => add_le_add (h2 l) (h3 l)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

end coarse

end Band
