import Access.Region
import Access.Decompose
/-! A square integrable displacement can be cut at a bounded level. The cut can be placed so that predictions from any
information lose almost nothing: the part between the levels is small, and the part above the upper level has a small
mean absolute value compared with the lower level. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ}

/-- Root mean square. -/
def rms (P : Measure Ω) (f : Ω → ℝ) : ℝ := √(∫ x, f x ^ 2 ∂P)

theorem rms_nonneg (P : Measure Ω) (f : Ω → ℝ) : 0 ≤ rms P f := Real.sqrt_nonneg _
theorem rms_sq (P : Measure Ω) (f : Ω → ℝ) : rms P f ^ 2 = ∫ x, f x ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

theorem rms_norm (hf : MemLp f 2 P) : rms P f = ‖hf.toLp f‖ := by
  rw [rms, ← Access.norm_toLp_sq hf, Real.sqrt_sq (norm_nonneg _)]

theorem rms_add (hf : MemLp f 2 P) (hg : MemLp g 2 P) : rms P (fun x => f x + g x) ≤ rms P f + rms P g := by
  have h : MemLp (fun x => f x + g x) 2 P := hf.add hg
  rw [rms_norm hf, rms_norm hg, rms_norm h]
  have e : h.toLp (fun x => f x + g x) = hf.toLp f + hg.toLp g := MemLp.toLp_add hf hg
  rw [e]; exact norm_add_le _ _

theorem rms_mono (h : ∀ x, f x ^ 2 ≤ g x ^ 2) (hg : MemLp g 2 P) : rms P f ≤ rms P g :=
  Real.sqrt_le_sqrt (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hg.integrable_sq (Eventually.of_forall h))

theorem rms_le {c : ℝ} (hc : 0 ≤ c) (h : ∫ x, f x ^ 2 ∂P ≤ c ^ 2) : rms P f ≤ c := Real.sqrt_le_iff.2 ⟨hc, h⟩

/-- The error of the best prediction. -/
def rest (m : MeasurableSpace Ω) {m0 : MeasurableSpace Ω} (P : Measure Ω) (f : Ω → ℝ) (x : Ω) : ℝ := f x - (P[f | m]) x

theorem rest_memLp (hf : MemLp f 2 P) : MemLp (rest m P f) 2 P := hf.sub (hf.condExp (by norm_num))

theorem rest_best (hm : m ≤ m0) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hgm : StronglyMeasurable[m] g) :
    rms P (rest m P f) ≤ rms P fun x => f x - g x := Real.sqrt_le_sqrt (Access.condExp_best hm hf hg hgm)

theorem rest_add (hm : m ≤ m0) (hf : MemLp f 2 P) (hg : MemLp g 2 P) : rms P (rest m P fun x => f x + g x) ≤ rms P (rest m P f) + rms P g := by
  have h1 := rest_best hm (f := fun x => f x + g x) (hf.add hg) (hf.condExp (m := m) (by norm_num)) stronglyMeasurable_condExp
  refine h1.trans (le_trans (le_of_eq ?_) (rms_add (rest_memLp (m := m) hf) hg))
  congr 1; funext x; simp only [rest]; ring

theorem pull_condExp (hm : m ≤ m0) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hgm : StronglyMeasurable[m] g) :
    ∫ x, g x * (P[f | m]) x ∂P = ∫ x, g x * f x ∂P := by
  have h1 : Integrable (g * f) P := hg.integrable_mul hf
  have h2 := integral_condExp hm (f := g * f) (μ := P)
  refine Eq.trans ?_ h2
  exact (integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hgm h1 (hf.integrable (by norm_num)))).symm

/-- A bounded part and a part with small mean absolute value, never both present: the errors of prediction nearly add up. -/
theorem rest_split (hm : m ≤ m0) (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hfg : ∀ x, f x * g x = 0) {M β : ℝ} (hM : 0 ≤ M) (hfM : ∀ x, |f x| ≤ M)
    (hβ : ∫ x, |g x| ∂P ≤ β) : rms P (rest m P f) ^ 2 ≤ rms P (rest m P fun x => f x + g x) ^ 2 + 2 * M * β := by
  rw [rms_sq, rms_sq]
  have ef : MemLp (P[f | m]) 2 P := hf.condExp (by norm_num)
  have eg : MemLp (P[g | m]) 2 P := hg.condExp (by norm_num)
  have h1 : (P[fun x => f x + g x | m]) =ᵐ[P] fun x => (P[f | m]) x + (P[g | m]) x := condExp_add (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) m
  have h2 : ∀ᵐ x ∂P, |(P[f | m]) x| ≤ M := ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall hfM)
  have i1 := (rest_memLp (m := m) hf).integrable_sq
  have i2 := (rest_memLp (m := m) (f := fun x => f x + g x) (hf.add hg)).integrable_sq
  have i3 : Integrable (fun x => (P[f | m]) x * g x) P := ef.integrable_mul hg
  have i4 : Integrable (fun x => (P[g | m]) x * f x) P := eg.integrable_mul hf
  have i5 : Integrable (fun x => (P[g | m]) x * (P[f | m]) x) P := eg.integrable_mul ef
  have h4 : ∫ x, (P[g | m]) x * (P[f | m]) x ∂P = ∫ x, (P[g | m]) x * f x ∂P := pull_condExp hm hf eg stronglyMeasurable_condExp
  have h5 : -(M * β) ≤ -∫ x, (P[f | m]) x * g x ∂P := by
    refine neg_le_neg ?_
    calc ∫ x, (P[f | m]) x * g x ∂P ≤ ∫ x, M * |g x| ∂P := by
          refine integral_mono_ae i3 ((hg.integrable (by norm_num)).abs.const_mul _) ?_
          filter_upwards [h2] with x hx
          refine (le_abs_self _).trans ?_
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ ≤ M * β := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hβ hM
  have h6 : ∫ x, rest m P f x ^ 2 + 2 * (-((P[f | m]) x * g x) - ((P[g | m]) x * f x - (P[g | m]) x * (P[f | m]) x)) ∂P ≤ ∫ x, rest m P (fun x => f x + g x) x ^ 2 ∂P := by
    refine integral_mono_ae (i1.add ((i3.neg.sub (i4.sub i5)).const_mul 2)) i2 ?_
    filter_upwards [h1] with x hx
    simp only [rest, hx]
    nlinarith [hfg x, sq_nonneg (g x - (P[g | m]) x)]
  have h7 : ∫ x, rest m P f x ^ 2 + 2 * (-((P[f | m]) x * g x) - ((P[g | m]) x * f x - (P[g | m]) x * (P[f | m]) x)) ∂P =
      ∫ x, rest m P f x ^ 2 ∂P + 2 * (-∫ x, (P[f | m]) x * g x ∂P) := by
    have h9 := integral_add (μ := P) (f := fun x => rest m P f x ^ 2)
      (g := fun x => 2 * (-((P[f | m]) x * g x) - ((P[g | m]) x * f x - (P[g | m]) x * (P[f | m]) x))) i1 ((i3.neg.sub (i4.sub i5)).const_mul 2)
    rw [h9, integral_const_mul]
    congr 2
    have h8 := integral_sub (μ := P) (f := fun x => -((P[f | m]) x * g x)) (g := fun x => (P[g | m]) x * f x - (P[g | m]) x * (P[f | m]) x) i3.neg (i4.sub i5)
    rw [h8, integral_neg, integral_sub i4 i5, h4, sub_self, sub_zero]
  rw [h7] at h6
  linarith

variable {r : ℕ} {D : Ω → Fin r → ℝ}

/-- The displacement, where it is at most `M`. -/
def trim (M : ℝ) (D : Ω → Fin r → ℝ) (x : Ω) : Fin r → ℝ := if D x ⬝ᵥ D x ≤ M ^ 2 then D x else 0

theorem dot_sq_le (a x : Fin r → ℝ) : (a ⬝ᵥ x) ^ 2 ≤ (a ⬝ᵥ a) * (x ⬝ᵥ x) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a x
  simpa [dotProduct, sq] using h

theorem dot_pos (x : Fin r → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem trim_meas {_ : MeasurableSpace Ω} (hD : Measurable D) (M : ℝ) : Measurable (trim M D) := by
  have h : Measurable fun x => D x ⬝ᵥ D x := by unfold dotProduct; fun_prop
  exact Measurable.ite (measurableSet_le h measurable_const) hD measurable_const

theorem trim_len (M : ℝ) (x : Ω) : trim M D x ⬝ᵥ trim M D x ≤ M ^ 2 := by
  unfold trim; split_ifs with h
  · exact h
  · simpa using sq_nonneg M

theorem trim_sq (M : ℝ) (a : Fin r → ℝ) (x : Ω) : (a ⬝ᵥ trim M D x) ^ 2 ≤ (a ⬝ᵥ D x) ^ 2 := by
  unfold trim; split_ifs with h
  · exact le_rfl
  · simpa using sq_nonneg (a ⬝ᵥ D x)

theorem dot_memLp (hD : MemLp D 2 P) (a : Fin r → ℝ) : MemLp (fun x => a ⬝ᵥ D x) 2 P := by
  unfold dotProduct
  exact memLp_finsetSum _ fun i _ => ((memLp_pi_iff.1 hD) i).const_mul (a i)

theorem len_int (hD : MemLp D 2 P) : Integrable (fun x => D x ⬝ᵥ D x) P := by
  unfold dotProduct
  exact integrable_finsetSum _ fun i _ => ((memLp_pi_iff.1 hD) i).integrable_mul ((memLp_pi_iff.1 hD) i)

theorem trim_memLp (hm : Measurable D) (hD : MemLp D 2 P) (M : ℝ) : MemLp (trim M D) 2 P := by
  refine hD.mono (trim_meas hm M).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  unfold trim; split_ifs
  · exact le_rfl
  · simp

/-- **Cutting a displacement.** For given `e` and `L` there is a bound `M'` such that every displacement of mean square at
most `C` can be cut at a level between `L` and `M'` at a cost of at most `e` in the root mean square error of every prediction. -/
theorem trim_exists (r : ℕ) {C e L : ℝ} (hC : 0 ≤ C) (he : 0 < e) (hL : 0 < L) : ∃ M' : ℝ, ∀ (Ω : Type*) [m0 : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (D : Ω → Fin r → ℝ),
    Measurable D → MemLp D 2 P → ∫ x, D x ⬝ᵥ D x ∂P ≤ C → ∃ M, L ≤ M ∧ M ≤ M' ∧ ∀ m ≤ m0, ∀ a : Fin r → ℝ,
      rms P (rest m P fun x => a ⬝ᵥ trim M D x) ≤ rms P (rest m P fun x => a ⬝ᵥ D x) + e * √(a ⬝ᵥ a) := by
  obtain ⟨K, hK⟩ := exists_nat_gt (4 * C / e ^ 2)
  have hK0 : (0:ℝ) < K := lt_of_le_of_lt (by positivity) hK
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = 1 + 8 * C / e ^ 2 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact le_add_of_nonneg_right (by positivity)
  have hR0 : 0 < R := by linarith
  refine ⟨L * R ^ K, fun Ω _ P _ D hDm hD hr => ?_⟩
  let N (i : ℕ) : ℝ := L * R ^ i
  have hN (i : ℕ) : 0 < N i := by positivity
  have hN1 (i : ℕ) : N (i + 1) = R * N i := by simp only [N, pow_succ]; ring
  have hmono : Monotone N := fun i j h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR1 h) hL.le
  let φ (i : ℕ) : ℝ := ∫ x, trim (N i) D x ⬝ᵥ trim (N i) D x ∂P
  have hφ (i : ℕ) : Integrable (fun x => trim (N i) D x ⬝ᵥ trim (N i) D x) P := len_int (trim_memLp hDm hD _)
  -- one band has little mass
  obtain ⟨i, hi, hb⟩ : ∃ i ∈ Finset.range K, φ (i + 1) - φ i ≤ C / K := by
    refine Finset.exists_le_of_sum_le ⟨0, Finset.mem_range.2 (by exact_mod_cast hK0)⟩ ?_
    rw [Finset.sum_range_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hK0.ne']
    have h1 : 0 ≤ φ 0 := integral_nonneg fun x => dot_pos _
    have h2 : φ K ≤ ∫ x, D x ⬝ᵥ D x ∂P := by
      refine integral_mono (hφ K) (len_int hD) fun x => ?_
      change trim (N K) D x ⬝ᵥ trim (N K) D x ≤ D x ⬝ᵥ D x
      unfold trim; split_ifs
      · exact le_rfl
      · simpa using dot_pos (D x)
    linarith
  refine ⟨N i, ?_, ?_, fun m hm a => ?_⟩
  · exact le_mul_of_one_le_right hL.le (one_le_pow₀ hR1)
  · exact hmono (Finset.mem_range.1 hi).le
  set A := √(a ⬝ᵥ a) with hA
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hA2 : A ^ 2 = a ⬝ᵥ a := Real.sq_sqrt (dot_pos a)
  have hsq : N i ^ 2 ≤ N (i + 1) ^ 2 := pow_le_pow_left₀ (hN i).le (hmono (Nat.le_succ i)) 2
  let s (x : Ω) : ℝ := a ⬝ᵥ trim (N i) D x
  let q (x : Ω) : ℝ := a ⬝ᵥ trim (N (i + 1)) D x - a ⬝ᵥ trim (N i) D x
  let b (x : Ω) : ℝ := a ⬝ᵥ D x - a ⬝ᵥ trim (N (i + 1)) D x
  have ms : MemLp s 2 P := dot_memLp (trim_memLp hDm hD _) a
  have mq : MemLp q 2 P := (dot_memLp (trim_memLp hDm hD _) a).sub ms
  have mb : MemLp b 2 P := (dot_memLp hD a).sub (dot_memLp (trim_memLp hDm hD _) a)
  have hs (x : Ω) : |s x| ≤ A * N i := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hA2]
    exact (dot_sq_le _ _).trans (mul_le_mul_of_nonneg_left (trim_len _ x) (dot_pos a))
  have hsb (x : Ω) : s x * b x = 0 := by
    simp only [s, b, trim]
    by_cases h1 : D x ⬝ᵥ D x ≤ N i ^ 2
    · rw [if_pos (h1.trans hsq), sub_self, mul_zero]
    · rw [if_neg h1, dotProduct_zero, zero_mul]
  have hβ : ∫ x, |b x| ∂P ≤ A * (C / N (i + 1)) := by
    calc ∫ x, |b x| ∂P ≤ ∫ x, A / N (i + 1) * (D x ⬝ᵥ D x) ∂P := by
          refine integral_mono (mb.integrable (by norm_num)).abs ((len_int hD).const_mul _) fun x => ?_
          have h3 : 0 ≤ A / N (i + 1) * (D x ⬝ᵥ D x) := mul_nonneg (div_nonneg hA0 (hN _).le) (dot_pos _)
          simp only [b, trim]
          split_ifs with h1
          · simpa using h3
          · rw [dotProduct_zero, sub_zero]
            refine abs_le_of_sq_le_sq ((dot_sq_le _ _).trans ?_) h3
            rw [← hA2, mul_pow, div_pow, div_mul_eq_mul_div, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            rw [le_div_iff₀ (pow_pos (hN _) 2), sq (D x ⬝ᵥ D x)]
            exact mul_le_mul_of_nonneg_left (not_le.1 h1).le (dot_pos _)
      _ ≤ A * (C / N (i + 1)) := by
          rw [integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr (hN _).le) hA0
  have hq : rms P (fun x => -q x) ≤ e / 2 * A := by
    refine rms_le (by positivity) ?_
    calc ∫ x, (-q x) ^ 2 ∂P ≤ ∫ x, A ^ 2 * (trim (N (i + 1)) D x ⬝ᵥ trim (N (i + 1)) D x - trim (N i) D x ⬝ᵥ trim (N i) D x) ∂P := by
          refine integral_mono mq.neg.integrable_sq (((hφ (i + 1)).sub (hφ i)).const_mul _) fun x => ?_
          simp only [q, trim, neg_sq, hA2]
          by_cases h1 : D x ⬝ᵥ D x ≤ N i ^ 2
          · rw [if_pos (h1.trans hsq), if_pos h1]; simp
          · rw [if_neg h1]
            split_ifs
            · simpa using dot_sq_le a (D x)
            · simp
      _ = A ^ 2 * (φ (i + 1) - φ i) := by rw [integral_const_mul, integral_sub (hφ _) (hφ _)]
      _ ≤ A ^ 2 * (C / K) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ ≤ (e / 2 * A) ^ 2 := by
          rw [mul_pow, mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [div_lt_iff₀ (by positivity)] at hK
          rw [div_le_iff₀ hK0]; linarith
  have h1 := rest_split hm ms mb hsb (by positivity) hs hβ
  have h2 : rms P (rest m P fun x => s x + b x) ≤ rms P (rest m P fun x => a ⬝ᵥ D x) + e / 2 * A := by
    have h3 := rest_add hm (dot_memLp hD a) mq.neg
    have e1 : (fun x => a ⬝ᵥ D x + (-q) x) = fun x => s x + b x := by funext x; simp only [s, b, q, Pi.neg_apply]; ring
    rw [e1] at h3
    exact h3.trans (add_le_add le_rfl hq)
  have h4 : 2 * (A * N i) * (A * (C / N (i + 1))) ≤ (e / 2 * A) ^ 2 := by
    rw [hN1]
    have h5 : 2 * (A * N i) * (A * (C / (R * N i))) = 2 * C / R * A ^ 2 := by have := (hN i).ne'; field_simp
    rw [h5, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_le_iff₀ hR0, hR]
    have h6 : (e / 2) ^ 2 * (1 + 8 * C / e ^ 2) = e ^ 2 / 4 + 2 * C := by field_simp; ring
    rw [h6]; linarith [sq_nonneg e]
  have h0 := rms_nonneg P (rest m P fun x => a ⬝ᵥ D x)
  have h7 : rms P (rest m P s) ^ 2 ≤ (rms P (rest m P fun x => a ⬝ᵥ D x) + e / 2 * A + e / 2 * A) ^ 2 := by
    have h8 := pow_le_pow_left₀ (rms_nonneg _ _) h2 2
    have h9 : 0 ≤ (rms P (rest m P fun x => a ⬝ᵥ D x) + e / 2 * A) * (e / 2 * A) := by positivity
    calc _ ≤ (rms P (rest m P fun x => a ⬝ᵥ D x) + e / 2 * A) ^ 2 + (e / 2 * A) ^ 2 := h1.trans (add_le_add h8 h4)
      _ ≤ _ := by linarith [add_sq (rms P (rest m P fun x => a ⬝ᵥ D x) + e / 2 * A) (e / 2 * A)]
  have h10 := abs_le_of_sq_le_sq h7 (by positivity)
  exact ((le_abs_self _).trans h10).trans (le_of_eq (by ring))
end Multi
#print axioms Multi.trim_exists
