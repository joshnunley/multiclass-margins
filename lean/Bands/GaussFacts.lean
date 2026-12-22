import Bands.HeatShape
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Order.IntermediateValue

/-! Integration by parts and moments for a Gaussian increment, and the variance of the
expected distance to a point. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace Band

variable {s t : ℝ}

lemma dens_deriv (ht : 0 < t) (u : ℝ) : HasDerivAt (dens t) (-(u / t) * dens t u) u := by
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * t)) (-(u / t)) u := by
    have := ((hasDerivAt_pow 2 u).neg).div_const (2 * t)
    convert! this using 1
    field_simp
    norm_num [mul_comm]
  have h2 := (h1.exp).const_mul (√(2 * Real.pi * t))⁻¹
  convert! h2 using 1
  unfold dens; ring

lemma pow_int (t : ℝ) (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gauss t) := by
  have h : MemLp (id : ℝ → ℝ) (n : ℝ≥0) (gauss t) := memLp_id_gaussianReal (n : ℝ≥0)
  have h2 := h.integrable_norm_pow' 
  refine (h2.mono' (by fun_prop) (Eventually.of_forall fun x => ?_))
  rw [norm_pow, id]

lemma dens_pow_int (ht : 0 < t) (n : ℕ) : Integrable fun x => dens t x * x ^ n := by
  have h := pow_int t n
  rw [gauss, gaussianReal_of_var_ne_zero _ (by simpa using ht)] at h
  rw [integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
    (Eventually.of_forall fun x => gaussianPDF_lt_top)] at h
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [toReal_gaussianPDF, dens_eq ht, smul_eq_mul]

/-- Moments by integration by parts. -/
lemma moment_step (ht : 0 < t) (n : ℕ) :
    ∫ x, x ^ (n + 2) ∂gauss t = t * ((n + 1) * ∫ x, x ^ n ∂gauss t) := by
  rw [integral_gauss ht, integral_gauss ht]
  have hd : ∀ x, HasDerivAt (fun x => dens t x * x ^ (n + 1))
      ((n + 1) * (dens t x * x ^ n) - t⁻¹ * (dens t x * x ^ (n + 2))) x := by
    intro x
    convert! (dens_deriv ht x).mul (hasDerivAt_pow (n + 1) x) using 1
    push_cast
    field_simp
    ring
  have h1 := (dens_pow_int ht n).const_mul ((n : ℝ) + 1)
  have h2 := (dens_pow_int ht (n + 2)).const_mul t⁻¹
  have h := integral_eq_zero_of_hasDerivAt_of_integrable hd (h1.sub h2) (dens_pow_int ht (n + 1))
  rw [integral_sub h1 h2, integral_const_mul, integral_const_mul, sub_eq_zero] at h
  rw [h]
  field_simp

lemma moment_one (t : ℝ) : ∫ x, x ∂gauss t = 0 := integral_id_gaussianReal

lemma moment_two (ht : 0 < t) : ∫ x, x ^ 2 ∂gauss t = t := by
  have := moment_step ht 0
  simpa using this

lemma moment_two' (ht : 0 ≤ t) : ∫ x, x ^ 2 ∂gauss t = t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [gauss, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac]; norm_num
  · exact moment_two ht

lemma moment_even : ∫ x, x ^ 4 ∂gauss 1 = 3 ∧ ∫ x, x ^ 6 ∂gauss 1 = 15 := by
  have h2 := moment_two one_pos
  have h4 := moment_step one_pos 2
  have h6 := moment_step one_pos 4
  norm_num [h2] at h4
  norm_num [h4] at h6
  exact ⟨h4, h6⟩

lemma moment_odd : ∫ x, x ^ 3 ∂gauss 1 = 0 ∧ ∫ x, x ^ 5 ∂gauss 1 = 0 := by
  have h1 := moment_one 1
  have h3 := moment_step one_pos 1
  have h5 := moment_step one_pos 3
  norm_num [h1] at h3
  norm_num [h3] at h5
  exact ⟨h3, h5⟩

lemma pow_mul_int (t : ℝ) (n : ℕ) {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (h : ∀ x, |f x| ≤ a + b * |x|) : Integrable (fun x => x ^ n * f x) (gauss t) := by
  have h1 : Integrable (fun x => a * |x ^ n| + b * |x ^ (n + 1)|) (gauss t) :=
    ((pow_int t n).abs.const_mul a).add ((pow_int t (n + 1)).abs.const_mul b)
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |x ^ n| * |f x| ≤ |x ^ n| * (a + b * |x|) :=
        mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)
    _ = _ := by rw [pow_succ, abs_mul]; ring

/-- Integration by parts for the distance to the half line beyond `a`. -/
theorem stein_gap (ht : 0 ≤ t) (a : ℝ) :
    ∫ x, -x * max (a - x) 0 ∂gauss t = t * (gauss t).real (Iio a) := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [gauss, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac]; simp
  have hd : ∀ x, HasDerivAt (fun x => t * dens t x * (a - x))
      (dens t x * (-x * (a - x)) - t * dens t x) x := by
    intro x
    have h1 := ((dens_deriv ht x).const_mul t).mul ((hasDerivAt_id x).const_sub a)
    convert! h1 using 1
    simp only [id]
    field_simp
    ring
  have i0 := dens_pow_int ht 0
  have i1 := dens_pow_int ht 1
  have i2 := dens_pow_int ht 2
  have hi : Integrable fun x => dens t x * (-x * (a - x)) - t * dens t x := by
    refine ((i2.sub (i1.const_mul a)).sub (i0.const_mul t)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have hj : Integrable fun x => t * dens t x * (a - x) := by
    refine ((i0.const_mul (t * a)).sub (i1.const_mul t)).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]; ring
  have h0 := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := a) (fun x _ => hd x)
    hi.integrableOn hj.integrableOn
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hd x) hi.integrableOn h0
  have hk : IntegrableOn (fun x => dens t x * (-x * (a - x))) (Iic a) := by
    have := (hi.add (i0.const_mul t)).integrableOn (s := Iic a)
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  rw [integral_sub hk ((dens_int ht).const_mul t).integrableOn, integral_const_mul] at h
  simp only [sub_self, mul_zero, sub_eq_zero] at h
  have h1 : (gauss t).real (Iio a) = ∫ x in Iic a, dens t x := by
    rw [measureReal_def, gauss, gaussianReal_apply_eq_integral _ (by simpa using ht),
      ENNReal.toReal_ofReal (integral_nonneg fun x => gaussianPDFReal_nonneg _ _ _),
      ← integral_Iic_eq_integral_Iio]
    simp only [dens_eq ht]
  rw [h1, ← h, integral_gauss ht, ← integral_indicator measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ≤ a
  · simp only [indicator_of_mem (mem_Iic.2 hx), max_eq_left (sub_nonneg.2 hx)]
  · simp only [indicator_of_notMem (fun h => hx (mem_Iic.1 h))]
    rw [max_eq_right (by linarith)]; ring

/-- The variance of a decreasing function of slope at most one is at most its covariance with
the negative of the variable. -/
theorem variance_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ → ℝ} (hc : Continuous h)
    (h1 : ∀ x y, x ≤ y → 0 ≤ h x - h y ∧ h x - h y ≤ y - x)
    (i1 : Integrable h μ) (i2 : Integrable (fun x => h x ^ 2) μ)
    (i3 : Integrable (fun x : ℝ => x) μ) (i4 : Integrable (fun x => x * h x) μ)
    (hm : ∫ x, x ∂μ = 0) :
    ∫ x, h x ^ 2 ∂μ ≤ (∫ x, h x ∂μ) ^ 2 + ∫ x, -x * h x ∂μ := by
  set m := ∫ x, h x ∂μ with hmdef
  obtain ⟨ξ, hξ⟩ : ∃ ξ, h ξ = m :=
    mem_range_of_exists_le_of_exists_ge hc (exists_le_integral i1) (exists_integral_le i1)
  have key : ∀ x, h x ^ 2 ≤ 2 * m * h x - m ^ 2 + (ξ * h x - ξ * m + (-(x * h x) + m * x)) := by
    intro x
    have h2 : (h x - m) ^ 2 ≤ (ξ - x) * (h x - m) := by
      rw [← hξ]
      rcases le_total x ξ with h | h
      · have := h1 x ξ h; nlinarith
      · have := h1 ξ x h; nlinarith
    nlinarith
  have j1 : Integrable (fun x => 2 * m * h x - m ^ 2) μ :=
    (i1.const_mul _).sub (integrable_const _)
  have j2 : Integrable (fun x => ξ * h x - ξ * m) μ := (i1.const_mul _).sub (integrable_const _)
  have j3 : Integrable (fun x => -(x * h x) + m * x) μ := i4.neg.add (i3.const_mul m)
  have j4 : Integrable (fun x => ξ * h x - ξ * m + (-(x * h x) + m * x)) μ := j2.add j3
  have i5 : Integrable (fun x => -(x * h x)) μ := i4.neg
  have := integral_mono i2 (j1.add j4) key
  simp only [Pi.add_apply] at this
  rw [integral_add j1 j4, integral_add j2 j3, integral_add i5 (i3.const_mul m),
    integral_sub (i1.const_mul _) (integrable_const _),
    integral_sub (i1.const_mul _) (integrable_const _)] at this
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, ← hmdef] at this
  have e2 : ∫ x, m * x ∂μ = 0 := (integral_const_mul m fun x => x).trans (by rw [hm, mul_zero])
  rw [e2] at this
  have e : ∫ x, -x * h x ∂μ = ∫ x, -(x * h x) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
  rw [e]
  linarith

end Band
