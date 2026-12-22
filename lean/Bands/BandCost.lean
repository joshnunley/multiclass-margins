import Bands.NextStep
import Access.Decompose

/-! Lower bound for the price formula. A delayed displacement which moves the Gaussian sum out of the
band costs at least the answer of every price. The displacement is carried out by shifts at the
decreases of the price and one shift at the end. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix
namespace Band
open Access (Input inputs before Schedule Delayed)

variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- A known factor sees only the conditional expectation. -/
lemma pull {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (hm : m ≤ m0) {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hgm : StronglyMeasurable[m] g) :
    ∫ x, g x * (P[f | m]) x ∂P = ∫ x, g x * f x ∂P := by
  have h1 : Integrable (g * f) P := hg.integrable_mul hf
  have h2 := integral_condExp hm (f := g * f) (μ := P)
  refine Eq.trans ?_ h2
  exact (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hgm h1
    (hf.integrable (by norm_num)))).symm

section process
variable (J S) (D : Input 1 J → Fin 1 → ℝ)

/-- The displacement as predicted before step `j`. -/
def pred (j : ℕ) : Input 1 J → ℝ := (inputs J S)[fun p => D p 0 | before 1 J j]

/-- Mean square of the prediction. -/
def explained (j : ℕ) : ℝ := ∫ p, pred J S D j p ^ 2 ∂(inputs J S)

variable (P : ℕ → ℝ) (κ : ℝ)

/-- The rate of shift, the innovations so far multiplied by the prices at which they are paid. -/
def rate : ℕ → Input 1 J → ℝ
  | 0 => fun p => P 0 * κ * pred J S D 0 p
  | j + 1 => fun p => rate j p + P (j + 1) * κ * (pred J S D (j + 1) p - pred J S D j p)

/-- The position after the first `j` steps, on the scale `ρ`. -/
def place (ρ : ℝ) : ℕ → Input 1 J → ℝ
  | 0 => fun _ => 0
  | j + 1 => fun p => place ρ j p + (1 / P j - 1 / P (j + 1)) * rate J S D P κ j p +
      ρ * (if h : j < J then p.2 ⟨j, h⟩ 0 else 0)

end process

section steps
variable {D : Input 1 J → Fin 1 → ℝ} {P : ℕ → ℝ} {κ ρ : ℝ}

lemma coord_memLp (hD : MemLp D 2 (inputs J S)) : MemLp (fun p => D p 0) 2 (inputs J S) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp_memLp' hD

lemma pred_meas (j : ℕ) : StronglyMeasurable[before 1 J j] (pred J S D j) :=
  stronglyMeasurable_condExp

lemma pred_memLp (hD : MemLp D 2 (inputs J S)) (j : ℕ) : MemLp (pred J S D j) 2 (inputs J S) :=
  (coord_memLp hD).condExp (by norm_num)

lemma rate_meas (j : ℕ) : StronglyMeasurable[before 1 J j] (rate J S D P κ j) := by
  induction j with
  | zero => exact stronglyMeasurable_const.mul (pred_meas 0)
  | succ j ih =>
    have hm := Access.before_mono 1 J (Nat.le_succ j)
    exact (ih.mono hm).add (stronglyMeasurable_const.mul
      ((pred_meas (j + 1)).sub ((pred_meas j).mono hm)))

lemma rate_memLp (hD : MemLp D 2 (inputs J S)) (j : ℕ) :
    MemLp (rate J S D P κ j) 2 (inputs J S) := by
  induction j with
  | zero => exact (pred_memLp hD 0).const_mul _
  | succ j ih => exact ih.add (((pred_memLp hD (j + 1)).sub (pred_memLp hD j)).const_mul _)

lemma increment_meas (j : ℕ) : Measurable[before 1 J (j + 1)]
    fun p : Input 1 J => if h : j < J then p.2 ⟨j, h⟩ 0 else 0 := by
  by_cases h : j < J
  · simp only [dif_pos h]
    have h1 : Measurable fun q : unitInterval × ({i : Fin J // i.1 < j + 1} → Fin 1 → ℝ) =>
        q.2 ⟨⟨j, h⟩, Nat.lt_succ_self j⟩ 0 := by fun_prop
    exact h1.comp (comap_measurable _)
  · simp only [dif_neg h]
    exact measurable_const

lemma place_meas (j : ℕ) : Measurable[before 1 J j] (place J S D P κ ρ j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hm := Access.before_mono 1 J (Nat.le_succ j)
    exact ((ih.mono hm le_rfl).add (((rate_meas j).measurable.mono hm le_rfl).const_mul _)).add
      ((increment_meas j).const_mul _)

/-- Predictions at a later time have the same products with what is known. -/
lemma pull_pred (hD : MemLp D 2 (inputs J S)) {i j : ℕ} (hij : i ≤ j) {g : Input 1 J → ℝ}
    (hg : MemLp g 2 (inputs J S)) (hgm : StronglyMeasurable[before 1 J i] g) :
    ∫ p, g p * pred J S D j p ∂(inputs J S) = ∫ p, g p * D p 0 ∂(inputs J S) :=
  pull (Access.before_le 1 J j) (coord_memLp hD) hg (hgm.mono (Access.before_mono 1 J hij))

/-- The shifts accumulate the innovations, which are uncorrelated. -/
lemma rate_sq (hD : MemLp D 2 (inputs J S)) (j : ℕ) :
    ∫ p, rate J S D P κ (j + 1) p ^ 2 ∂(inputs J S) =
      ∫ p, rate J S D P κ j p ^ 2 ∂(inputs J S) +
        κ ^ 2 * P (j + 1) ^ 2 * (explained J S D (j + 1) - explained J S D j) := by
  set R := rate J S D P κ j with hR
  set M := pred J S D j with hM
  set N := pred J S D (j + 1) with hN
  set c := P (j + 1) * κ with hc
  have r2 : MemLp R 2 (inputs J S) := rate_memLp hD j
  have m2 : MemLp M 2 (inputs J S) := pred_memLp hD j
  have n2 : MemLp N 2 (inputs J S) := pred_memLp hD (j + 1)
  have e1 : ∫ p, R p * N p ∂(inputs J S) = ∫ p, R p * M p ∂(inputs J S) :=
    (pull_pred hD (Nat.le_succ j) r2 (rate_meas j)).trans
      (pull_pred hD le_rfl r2 (rate_meas j)).symm
  have e2 : ∫ p, M p * N p ∂(inputs J S) = ∫ p, M p * M p ∂(inputs J S) :=
    (pull_pred hD (Nat.le_succ j) m2 (pred_meas j)).trans
      (pull_pred hD le_rfl m2 (pred_meas j)).symm
  have i1 : Integrable (fun p => R p ^ 2) (inputs J S) := r2.integrable_sq
  have i2 : Integrable (fun p => R p * N p) (inputs J S) := r2.integrable_mul n2
  have i3 : Integrable (fun p => R p * M p) (inputs J S) := r2.integrable_mul m2
  have i4 : Integrable (fun p => N p ^ 2) (inputs J S) := n2.integrable_sq
  have i5 : Integrable (fun p => M p * N p) (inputs J S) := m2.integrable_mul n2
  have i6 : Integrable (fun p => M p * M p) (inputs J S) := m2.integrable_mul m2
  have e : ∀ p, rate J S D P κ (j + 1) p ^ 2 = R p ^ 2 + (2 * c) * (R p * N p - R p * M p) +
      c ^ 2 * (N p ^ 2 - 2 * (M p * N p) + M p * M p) := fun p => by
    simp only [rate, ← hR, ← hM, ← hN, ← hc]; ring
  simp_rw [e]
  have k1 : Integrable (fun p => (2 * c) * (R p * N p - R p * M p)) (inputs J S) :=
    (i2.sub i3).const_mul _
  have k0 : Integrable (fun p => 2 * (M p * N p)) (inputs J S) := i5.const_mul 2
  have k2 : Integrable (fun p => N p ^ 2 - 2 * (M p * N p)) (inputs J S) := i4.sub k0
  have k3 : Integrable (fun p => R p ^ 2 + (2 * c) * (R p * N p - R p * M p)) (inputs J S) :=
    i1.add k1
  have k4 : Integrable (fun p => c ^ 2 * (N p ^ 2 - 2 * (M p * N p) + M p * M p)) (inputs J S) :=
    (k2.add i6).const_mul _
  rw [integral_add k3 k4, integral_add i1 k1, integral_const_mul,
    integral_sub i2 i3, integral_const_mul, integral_add k2 i6, integral_sub i4 k0,
    integral_const_mul, e1, e2]
  have e3 : ∫ p, M p * M p ∂(inputs J S) = explained J S D j := by
    unfold explained; exact integral_congr_ae (Eventually.of_forall fun p => by simp [← hM, sq])
  have e4 : ∫ p, N p ^ 2 ∂(inputs J S) = explained J S D (j + 1) := rfl
  rw [e3, e4, hc]
  ring

/-- One step of the comparison with the recursion. -/
lemma place_step (hS : Schedule J S) (hD : MemLp D 2 (inputs J S)) {V : ℕ → ℝ → ℝ}
    (hT : Track J (fun j => ρ ^ 2 * S j 0 0) V P) {j : ℕ} (hj : j < J) :
    ∫ p, V j (place J S D P κ ρ j p) ∂(inputs J S) ≤
      ∫ p, V (j + 1) (place J S D P κ ρ (j + 1) p) ∂(inputs J S) +
        (1 / P j - 1 / P (j + 1)) * ∫ p, rate J S D P κ j p ^ 2 ∂(inputs J S) := by
  set c := 1 / P j - 1 / P (j + 1) with hc
  have hle := Access.before_le 1 J
  have hV := hT.prof j hj.le
  have hV' := hT.prof (j + 1) hj
  have hs : 0 ≤ ρ ^ 2 * (S (j + 1) - S j) 0 0 :=
    mul_nonneg (sq_nonneg _) (hS.mono j hj).diag_nonneg
  have hY : Measurable[before 1 J j]
      fun p => place J S D P κ ρ j p + c * rate J S D P κ j p :=
    (place_meas j).add ((rate_meas j).measurable.const_mul _)
  have h1 := fresh ⟨j, hj⟩ hY hV' hS ρ
  have e : ∀ p, place J S D P κ ρ (j + 1) p =
      place J S D P κ ρ j p + c * rate J S D P κ j p + ρ * p.2 ⟨j, hj⟩ 0 := fun p => by
    simp only [place, dif_pos hj, ← hc]
  simp_rw [e]
  rw [h1]
  have b : ∀ {f : ℝ → ℝ}, Profile f → ∀ {Y : Input 1 J → ℝ}, Measurable Y →
      Integrable (fun p => f (Y p)) (inputs J S) := fun hf _ hYm =>
    Integrable.of_bound (hf.cont.measurable.comp hYm).aestronglyMeasurable _
      (Eventually.of_forall fun _ => hf.bound _)
  have r2 : Integrable (fun p => rate J S D P κ j p ^ 2) (inputs J S) :=
    (rate_memLp hD j).integrable_sq
  have i1 := b (hV'.heat hs) (hY.mono (hle j) le_rfl)
  rw [← integral_const_mul, ← integral_add i1 (r2.const_mul c)]
  refine integral_mono (b hV ((place_meas j).mono (hle j) le_rfl)) (i1.add (r2.const_mul c))
    fun p => ?_
  have h2 := hT.step j hj (place J S D P κ ρ j p) (rate J S D P κ j p)
  simp only [← mul_sub] at h2
  exact h2

/-- All steps. -/
lemma place_steps (hS : Schedule J S) (hD : MemLp D 2 (inputs J S)) {V : ℕ → ℝ → ℝ}
    (hT : Track J (fun j => ρ ^ 2 * S j 0 0) V P) {n : ℕ} (hn : n ≤ J) :
    V 0 0 ≤ ∫ p, V n (place J S D P κ ρ n p) ∂(inputs J S) +
      ∑ j ∈ Finset.range n, (1 / P j - 1 / P (j + 1)) *
        ∫ p, rate J S D P κ j p ^ 2 ∂(inputs J S) := by
  induction n with
  | zero => simp [place]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith [ih (by omega), place_step (κ := κ) hS hD hT (show n < J by omega)]

/-- The shifts add up to the prediction. -/
lemma place_eq (hP : ∀ j ≤ J, 0 < P j) {n : ℕ} (hn : n ≤ J) (p : Input 1 J) :
    place J S D P κ ρ n p + rate J S D P κ n p / P n =
      ρ * ∑ j ∈ Finset.range n, (if h : j < J then p.2 ⟨j, h⟩ 0 else 0) +
        κ * pred J S D n p := by
  induction n with
  | zero =>
    have := hP 0 hn
    simp only [place, rate, Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
    field_simp
  | succ n ih =>
    have h1 := hP (n + 1) hn
    have h2 := hP n (by omega)
    have h3 := ih (by omega)
    rw [Finset.sum_range_succ, mul_add]
    have h4 : ρ * ∑ j ∈ Finset.range n, (if h : j < J then p.2 ⟨j, h⟩ 0 else 0) =
        place J S D P κ ρ n p + rate J S D P κ n p / P n - κ * pred J S D n p := by linarith
    rw [h4]
    simp only [place, rate]
    field_simp
    ring

lemma before_top : before 1 J J = (inferInstance : MeasurableSpace (Input 1 J)) := by
  refine le_antisymm (Access.before_le 1 J J) ?_
  let f : unitInterval × ({k : Fin J // k.1 < J} → Fin 1 → ℝ) → Input 1 J :=
    fun q => (q.1, fun k => q.2 ⟨k, k.2⟩)
  have hf : Measurable f := by unfold f; fun_prop
  have h : Measurable[before 1 J J] (id : Input 1 J → Input 1 J) :=
    hf.comp (comap_measurable fun p : Input 1 J =>
      (p.1, fun i : {i : Fin J // i.1 < J} => p.2 i))
  intro s hs
  exact h hs

lemma pred_last (hD : Measurable D) (h2 : MemLp D 2 (inputs J S)) :
    pred J S D J = fun p => D p 0 := by
  have h : Measurable fun p => D p 0 := (measurable_pi_apply 0).comp hD
  refine condExp_of_stronglyMeasurable (Access.before_le 1 J J) ?_
    ((coord_memLp h2).integrable (by norm_num))
  rw [before_top]
  exact h.stronglyMeasurable

/-- The residual bounds in terms of the predictions. -/
lemma energy_gap (hD : Delayed J S 1 D) {j : ℕ} (hj : j < J) :
    explained J S D J - explained J S D j ≤ 1 - S (j + 1) 0 0 := by
  have h := hD.delay j hj (fun _ => 1)
  have e0 : ((fun _ => 1 : Fin 1 → ℝ) ⬝ᵥ (1 - S (j + 1)) *ᵥ (fun _ => 1) : ℝ) =
      1 - S (j + 1) 0 0 := by simp [dotProduct, Matrix.mulVec]
  rw [e0] at h
  have hc := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp_condExp_comm
    (m := before 1 J j) (hD.sq.integrable (by norm_num))
  have h1 : ∫ p, (D p 0 - pred J S D j p) ^ 2 ∂(inputs J S) ≤ 1 - S (j + 1) 0 0 := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) h
    filter_upwards [hc] with p hp
    have : ((inputs J S)[D | before 1 J j]) p 0 = pred J S D j p := hp
    simp [dotProduct, this]
  have d2 := coord_memLp hD.sq
  have m2 := pred_memLp hD.sq j
  have i1 : Integrable (fun p => D p 0 ^ 2) (inputs J S) := d2.integrable_sq
  have i2 : Integrable (fun p => pred J S D j p * D p 0) (inputs J S) := m2.integrable_mul d2
  have i3 : Integrable (fun p => pred J S D j p ^ 2) (inputs J S) := m2.integrable_sq
  have e1 : ∫ p, pred J S D j p * D p 0 ∂(inputs J S) = explained J S D j := by
    rw [← pull_pred hD.sq le_rfl m2 (pred_meas j)]
    exact integral_congr_ae (Eventually.of_forall fun p => (sq _).symm)
  have e2 : ∀ p, (D p 0 - pred J S D j p) ^ 2 =
      D p 0 ^ 2 - 2 * (pred J S D j p * D p 0) + pred J S D j p ^ 2 := fun p => by ring
  simp_rw [e2] at h1
  have i4 : Integrable (fun p => 2 * (pred J S D j p * D p 0)) (inputs J S) := i2.const_mul 2
  have i5 : Integrable (fun p => D p 0 ^ 2 - 2 * (pred J S D j p * D p 0)) (inputs J S) :=
    i1.sub i4
  rw [integral_add i5 i3, integral_sub i1 i4, integral_const_mul, e1] at h1
  have e3 : explained J S D J = ∫ p, D p 0 ^ 2 ∂(inputs J S) := by
    unfold explained; rw [pred_last hD.meas hD.sq]
  have e4 : ∫ p, pred J S D j p ^ 2 ∂(inputs J S) = explained J S D j := rfl
  rw [e4] at h1
  linarith

lemma energy_total (hD : Delayed J S 1 D) : explained J S D J ≤ 1 := by
  have h := hD.total (fun _ => 1)
  have e0 : ((fun _ => 1 : Fin 1 → ℝ) ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (fun _ => 1) : ℝ) =
      1 := by simp [dotProduct]
  rw [e0] at h
  unfold explained
  rw [pred_last hD.meas hD.sq]
  refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))) h
  simp [dotProduct]

end steps

/-- The final shift, if the end point is outside the band up to an error. -/
lemma final_shift {q δ x z : ℝ} (hq : 0 < q) (hδ : 0 < δ) :
    base q 1 x ≤ (1 + δ) * (z ^ 2 / q) + (1 + 1 / δ) * q * (max (1 - |x + z / q|) 0) ^ 2 := by
  set e := max (1 - |x + z / q|) 0 with he
  have h0 : 0 ≤ e := le_max_right _ _
  have h1 : max (1 - |x|) 0 ≤ |z / q| + e := by
    refine max_le ?_ (by positivity)
    have h2 : 1 - |x + z / q| ≤ e := le_max_left _ _
    have h3 : |x + z / q| ≤ |x| + |z / q| := abs_add_le _ _
    linarith
  have h2 : (max (1 - |x|) 0) ^ 2 ≤ (|z / q| + e) ^ 2 :=
    pow_le_pow_left₀ (le_max_right _ _) h1 2
  have h3 : (|z / q| + e) ^ 2 ≤ (1 + δ) * (z / q) ^ 2 + (1 + 1 / δ) * e ^ 2 := by
    have h4 : 0 ≤ (δ * |z / q| - e) ^ 2 / δ := by positivity
    have h5 : (δ * |z / q| - e) ^ 2 / δ = δ * |z / q| ^ 2 - 2 * |z / q| * e + e ^ 2 / δ := by
      field_simp
      ring
    rw [h5, sq_abs] at h4
    have h6 : (|z / q| + e) ^ 2 = (z / q) ^ 2 + 2 * |z / q| * e + e ^ 2 := by
      rw [add_sq, sq_abs]
    rw [h6]
    have h7 : (1 + 1 / δ) * e ^ 2 = e ^ 2 + e ^ 2 / δ := by ring
    rw [h7]; linarith
  unfold base
  calc q * (max (1 - |x|) 0) ^ 2 ≤ q * ((1 + δ) * (z / q) ^ 2 + (1 + 1 / δ) * e ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) hq.le
    _ = _ := by field_simp

/-- The squared distance to the outside of the band. -/
def inside (a x : ℝ) : ℝ := (max (a - |x|) 0) ^ 2

/-- **Lower bound of the price formula.** The answer of every price of length `a⁻²` is at most
`u²`, up to the mean squared distance of the output from the outside of the band. -/
theorem answer_le {a : ℝ} (ha : 0 < a) {L : List (ℝ × ℝ)} (hL : IsPrice (1 / a ^ 2) L) :
    ∃ q : ℝ, 0 < q ∧ ∀ (J : ℕ) (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (D : Input 1 J → Fin 1 → ℝ)
      (u δ : ℝ), Schedule J S → Delayed J S 1 D → 0 < δ →
      answer L 0 ≤ (1 + δ) * u ^ 2 + (1 + 1 / δ) * (q / a ^ 2) *
        ∫ p, inside a (∑ j, p.2 j 0 + u * D p 0) ∂(inputs J S) := by
  obtain ⟨t, q, M, hLe, -, hq, -, -, -⟩ := hL.cases
  refine ⟨q, hq, fun J S D u δ hS hD hδ => ?_⟩
  have s0 : S 0 0 0 = 0 := by rw [hS.zero]; rfl
  have s1 : S J 0 0 = 1 := by rw [hS.one]; rfl
  have hτ : ∀ j < J, (1 / a) ^ 2 * S j 0 0 ≤ (1 / a) ^ 2 * S (j + 1) 0 0 := fun j hj => by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := (hS.mono j hj).diag_nonneg (i := 0)
    rw [Matrix.sub_apply] at this
    linarith
  obtain ⟨V, P, hT, ⟨q', hq', v1, v2, v3⟩, v4, v5⟩ := answer_track J
    (fun j => (1 / a) ^ 2 * S j 0 0) hτ hL (by simp only [s0, s1]; ring)
  obtain rfl : q = q' := v3 (t, q) (by rw [hLe]; rfl)
  set κ := u / a with hκ
  set c : ℕ → ℝ := fun j => ∫ p, rate J S D P κ j p ^ 2 ∂(inputs J S) with hc
  have h1 := place_steps (κ := κ) hS hD.sq hT le_rfl
  have hP := hT.pos
  -- the end point
  have hend : ∀ p, place J S D P κ (1 / a) J p + rate J S D P κ J p / q =
      (∑ j, p.2 j 0 + u * D p 0) / a := fun p => by
    have h := place_eq (S := S) (D := D) (κ := κ) (ρ := 1 / a) hP le_rfl p
    rw [v2, pred_last hD.meas hD.sq] at h
    rw [h, Finset.sum_range fun j => if h : j < J then p.2 ⟨j, h⟩ 0 else 0]
    simp only [Fin.is_lt, dite_true, Fin.eta, hκ]
    ring
  have hin : ∀ x, (max (1 - |x / a|) 0) ^ 2 = inside a x / a ^ 2 := fun x => by
    rw [inside, ← div_pow, ← max_div_div_right ha.le, zero_div, sub_div, div_self ha.ne', abs_div,
      abs_of_pos ha]
  have r2 : Integrable (fun p => rate J S D P κ J p ^ 2) (inputs J S) :=
    (rate_memLp hD.sq J).integrable_sq
  have hYm : Measurable fun p : Input 1 J => ∑ j, p.2 j 0 + u * D p 0 := by
    have : Measurable fun p => D p 0 := (measurable_pi_apply 0).comp hD.meas
    fun_prop
  have hi : Integrable (fun p : Input 1 J => inside a (∑ j, p.2 j 0 + u * D p 0))
      (inputs J S) := by
    refine Integrable.of_bound (C := a ^ 2) ?_ (Eventually.of_forall fun p => ?_)
    · exact ((by unfold inside; fun_prop : Continuous (inside a)).measurable.comp
        hYm).aestronglyMeasurable
    · rw [Real.norm_eq_abs, inside, abs_of_nonneg (sq_nonneg _)]
      have h0 := abs_nonneg (∑ j, p.2 j 0 + u * D p 0)
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) ha.le) 2
  have hVi : Integrable (fun p => V J (place J S D P κ (1 / a) J p)) (inputs J S) :=
    Integrable.of_bound ((hT.prof J le_rfl).cont.measurable.comp ((place_meas J).mono
      (Access.before_le 1 J J) le_rfl)).aestronglyMeasurable _
      (Eventually.of_forall fun _ => (hT.prof J le_rfl).bound _)
  have h2 : ∫ p, V J (place J S D P κ (1 / a) J p) ∂(inputs J S) ≤ (1 + δ) * (c J / q) +
      (1 + 1 / δ) * (q / a ^ 2) *
        ∫ p, inside a (∑ j, p.2 j 0 + u * D p 0) ∂(inputs J S) := by
    have k1 : Integrable (fun p => (1 + δ) * (rate J S D P κ J p ^ 2 / q)) (inputs J S) :=
      (r2.div_const q).const_mul _
    have k2 := hi.const_mul ((1 + 1 / δ) * (q / a ^ 2))
    calc _ ≤ ∫ p, ((1 + δ) * (rate J S D P κ J p ^ 2 / q) + (1 + 1 / δ) * (q / a ^ 2) *
          inside a (∑ j, p.2 j 0 + u * D p 0)) ∂(inputs J S) := by
          refine integral_mono hVi (k1.add k2) fun p => ?_
          have h := final_shift (x := place J S D P κ (1 / a) J p) (z := rate J S D P κ J p) hq hδ
          rw [hend p, hin] at h
          simp only
          rw [v1]
          refine h.trans (le_of_eq ?_)
          ring
      _ = _ := by
          rw [integral_add k1 k2, integral_const_mul, integral_const_mul, integral_div]
  -- the cost of the shifts
  have h3 := shift_cost (P := P) (e := explained J S D) (q := c) (k := κ ^ 2) J hP
    (by
      simp only [hc, rate, explained]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring))
    fun j _ => rate_sq hD.sq j
  have h4 := shift_budget (P := P) (e := explained J S D) (s := fun j => S j 0 0) J hT.mono
    (hP 0 (Nat.zero_le _)).le s0 s1 (energy_total hD) fun j hj => energy_gap hD hj
  have h5 : κ ^ 2 * ∑ j ∈ Finset.range J, P j * (S (j + 1) 0 0 - S j 0 0) ≤ u ^ 2 := by
    have e : κ ^ 2 * ∑ j ∈ Finset.range J, P j * (S (j + 1) 0 0 - S j 0 0) =
        u ^ 2 * ∑ j ∈ Finset.range J, P j * ((1 / a) ^ 2 * S (j + 1) 0 0 -
          (1 / a) ^ 2 * S j 0 0) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hκ]; ring
    rw [e]
    calc _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left (v5.trans hL.budget_le) (sq_nonneg u)
      _ = u ^ 2 := mul_one _
  have h6 : 0 ≤ ∑ j ∈ Finset.range J, (1 / P j - 1 / P (j + 1)) * c j :=
    Finset.sum_nonneg fun j hj => by
      have hj := Finset.mem_range.1 hj
      exact mul_nonneg (drop_size (hP j hj.le) (hT.mono j hj))
        (integral_nonneg fun _ => sq_nonneg _)
  rw [v2] at h3
  have h7 : ∑ j ∈ Finset.range J, (1 / P j - 1 / P (j + 1)) * c j + c J / q ≤ u ^ 2 :=
    h3.le.trans ((mul_le_mul_of_nonneg_left h4 (sq_nonneg κ)).trans h5)
  rw [v4] at h1
  have h8 := mul_nonneg hδ.le h6
  have h9 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ 1 + δ)
  have h10 : (1 + δ) * (∑ j ∈ Finset.range J, (1 / P j - 1 / P (j + 1)) * c j + c J / q) =
      ∑ j ∈ Finset.range J, (1 / P j - 1 / P (j + 1)) * c j +
        δ * ∑ j ∈ Finset.range J, (1 / P j - 1 / P (j + 1)) * c j + (1 + δ) * (c J / q) := by ring
  linarith

end Band
