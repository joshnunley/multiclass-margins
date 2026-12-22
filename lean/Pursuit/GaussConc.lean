import Pursuit.GaussJensen
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Probability.Moments.SubGaussian
/-! Gaussian concentration for Lipschitz functions, by the interpolation
argument of Maurey and Pisier. The constant is not the best one. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Convolution
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The rotated point and its velocity. -/
def arc (t : ℝ) (p : E × E) : E := Real.cos t • p.1 + Real.sin t • p.2
def vel (t : ℝ) (p : E × E) : E := -Real.sin t • p.1 + Real.cos t • p.2

theorem arc_deriv (p : E × E) (t : ℝ) : HasDerivAt (fun s => arc s p) (vel t p) t := by
  unfold arc vel
  exact ((Real.hasDerivAt_cos t).smul_const p.1).add ((Real.hasDerivAt_sin t).smul_const p.2)

theorem rotated_law (t : ℝ) :
    ((stdGaussian E).prod (stdGaussian E)).map (fun p => (arc t p, vel t p)) =
      (stdGaussian E).prod (stdGaussian E) := by
  have h := IsGaussian.map_rotation_eq_self (μ := stdGaussian E) (by simp) t
  convert h using 2
  funext p
  simp [ContinuousLinearMap.rotation_apply, arc, vel]

theorem arc_continuous : Continuous (fun q : ℝ × (E × E) => arc q.1 q.2) := by unfold arc; fun_prop
theorem vel_continuous : Continuous (fun q : ℝ × (E × E) => vel q.1 q.2) := by unfold vel; fun_prop

theorem arc_chain {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) (t : ℝ) :
    HasDerivAt (fun s => f (arc s p)) (fderiv ℝ f (arc t p) (vel t p)) t := by
  have h := (hf.differentiable one_ne_zero (arc t p)).hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun s => arc s p) t h (arc_deriv p t)

theorem arc_speed {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) :
    Continuous (fun t : ℝ => fderiv ℝ f (arc t p) (vel t p)) := by
  have h₀ : Continuous (fun t : ℝ => arc t p) := by unfold arc; fun_prop
  have h₂ : Continuous (fun t : ℝ => vel t p) := by unfold vel; fun_prop
  have h₁ : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  exact (Continuous.comp h₁ h₀).clm_apply h₂

theorem arc_between {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) (a b : ℝ) :
    ∫ t in a..b, fderiv ℝ f (arc t p) (vel t p) = f (arc b p) - f (arc a p) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => arc_chain hf p t)
    ((arc_speed hf p).intervalIntegrable _ _)

theorem arc_start (p : E × E) : arc 0 p = p.1 := by simp [arc]
theorem arc_stop (p : E × E) : arc (Real.pi / 2) p = p.2 := by simp [arc]

theorem arc_integral {f : E → ℝ} (hf : ContDiff ℝ 1 f) (p : E × E) :
    f p.2 - f p.1 = ∫ t in (0:ℝ)..(Real.pi / 2), fderiv ℝ f (arc t p) (vel t p) := by
  rw [arc_between hf p, arc_start, arc_stop]

/-- Exponential moment of the difference of two independent copies, smooth case. -/
theorem smooth_difference {f : E → ℝ} (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hL : LipschitzWith L f) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
  set γ := stdGaussian E
  set h : ℝ := Real.pi / 2 with hh
  have hpos : 0 < h := by positivity
  let ν : Measure ℝ := (ENNReal.ofReal h)⁻¹ • (volume.restrict (Ioc 0 h))
  have hν : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioc, sub_zero, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by simpa using hpos) ENNReal.ofReal_ne_top⟩
  let D : E → StrongDual ℝ E := fderiv ℝ f
  have hD : Continuous D := hf.continuous_fderiv one_ne_zero
  let G (q : ℝ × (E × E)) : ℝ := h * D (arc q.1 q.2) (vel q.1 q.2)
  have hG : Continuous G := by
    have h₁ : Continuous (fun q : ℝ × (E × E) => D (arc q.1 q.2)) := hD.comp arc_continuous
    exact continuous_const.mul (h₁.clm_apply vel_continuous)
  have hint (p : E × E) : f p.2 - f p.1 = ∫ t, G (t, p) ∂ν := by
    have hi := arc_integral hf p
    rw [← hh, intervalIntegral.integral_of_le hpos.le] at hi
    rw [integral_smul_measure, integral_const_mul, ← hi, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hpos.le, smul_eq_mul, inv_mul_cancel_left₀ hpos.ne']
  have hpt (p : E × E) : ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (G (t, p))) ∂ν := by
    rw [hint p]
    apply jensen_exp
    have hc : Continuous (fun t => G (t, p)) := hG.comp (continuous_id.prodMk continuous_const)
    exact ((hc.integrableOn_Icc (a := 0) (b := h)).mono_set Ioc_subset_Icc_self).smul_measure
      (by simpa using hpos)
  have hm : Measurable (fun q : ℝ × (E × E) => ENNReal.ofReal (Real.exp (G q))) :=
    (Real.continuous_exp.comp hG).measurable.ennreal_ofReal
  have hslice (t : ℝ) : ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
    have hr : Measurable (fun p : E × E => ENNReal.ofReal (Real.exp ((h • D p.1) p.2))) := by
      have : Continuous (fun p : E × E => (h • D p.1) p.2) :=
        ((hD.comp continuous_fst).const_smul h).clm_apply continuous_snd
      exact (Real.continuous_exp.comp this).measurable.ennreal_ofReal
    have hmap : Measurable (fun p : E × E => (arc t p, vel t p)) := by
      unfold arc vel; fun_prop
    calc ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ)
        = ∫⁻ p, ENNReal.ofReal (Real.exp ((h • D p.1) p.2)) ∂(γ.prod γ) := by
          conv_rhs => rw [← rotated_law (E := E) t]
          rw [lintegral_map hr hmap]
          rfl
      _ = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (Real.exp ((h • D x) y)) ∂γ ∂γ :=
          lintegral_prod _ hr.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) ∂γ := by
          apply lintegral_mono
          intro x
          change ∫⁻ y, ENNReal.ofReal (Real.exp ((h • D x) y)) ∂γ ≤ _
          rw [lintegral_exp_dual]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have hb : ‖D x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hL
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_pow, hh]
          have := pow_le_pow_left₀ (norm_nonneg _) hb 2
          nlinarith [sq_nonneg Real.pi]
      _ = _ := by simp
  calc ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂(γ.prod γ)
      ≤ ∫⁻ p, ∫⁻ t, ENNReal.ofReal (Real.exp (G (t, p))) ∂ν ∂(γ.prod γ) := lintegral_mono hpt
    _ = ∫⁻ t, ∫⁻ p, ENNReal.ofReal (Real.exp (G (t, p))) ∂(γ.prod γ) ∂ν :=
        lintegral_lintegral_swap (hm.comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) ∂ν := lintegral_mono hslice
    _ = _ := by simp

/-- A Lipschitz function is a uniform limit of smooth functions with the same constant. -/
theorem mollify {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E → ℝ, ContDiff ℝ 1 g ∧ LipschitzWith L g ∧ ∀ x, |g x - f x| ≤ L * δ := by
  let φ : ContDiffBump (0 : E) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let vol : Measure E := volume
  let g := φ.normed vol ⋆[ContinuousLinearMap.lsmul ℝ ℝ, vol] f
  have hc := hL.continuous
  have hsupp : HasCompactSupport (φ.normed vol) := φ.hasCompactSupport_normed
  have hex (x : E) : Integrable (fun t => φ.normed vol t • f (x - t)) vol := by
    have := (hsupp.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed
      (hc.locallyIntegrable (μ := vol))) x
    exact this
  refine ⟨g, hsupp.contDiff_convolution_left _ φ.contDiff_normed hc.locallyIntegrable, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have e : g x - g y = ∫ t, φ.normed vol t • (f (x - t) - f (y - t)) ∂vol := by
      simp only [smul_sub]
      rw [integral_sub (hex x) (hex y)]
      rfl
    rw [Real.dist_eq, e, ← Real.norm_eq_abs]
    calc ‖∫ t, φ.normed vol t • (f (x - t) - f (y - t)) ∂vol‖
        ≤ ∫ t, φ.normed vol t * (L * dist x y) ∂vol := by
          apply norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _)
          refine Eventually.of_forall fun t => ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (φ.nonneg_normed t)]
          apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed t)
          have := hL.dist_le_mul (x - t) (y - t)
          rwa [dist_sub_right, Real.dist_eq] at this
      _ = L * dist x y := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro x
    rw [← Real.dist_eq]
    apply φ.dist_normed_convolution_le hc.aestronglyMeasurable
    intro y hy
    exact (hL.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le L.2)

theorem difference_moment {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E)) ≤
      ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) := by
  set I := ∫⁻ p, ENNReal.ofReal (Real.exp (f p.2 - f p.1)) ∂((stdGaussian E).prod (stdGaussian E))
  have key (δ : ℝ) (hδ : 0 < δ) :
      I ≤ ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8)) := by
    obtain ⟨g, hg, hl, hd⟩ := mollify hL hδ
    calc I ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (2 * L * δ)) *
          ENNReal.ofReal (Real.exp (g p.2 - g p.1)) ∂((stdGaussian E).prod (stdGaussian E)) := by
          apply lintegral_mono
          intro p
          dsimp only
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          apply ENNReal.ofReal_le_ofReal
          apply Real.exp_le_exp.mpr
          have h₁ := abs_le.mp (hd p.1)
          have h₂ := abs_le.mp (hd p.2)
          linarith [h₁.1, h₁.2, h₂.1, h₂.2]
      _ = ENNReal.ofReal (Real.exp (2 * L * δ)) *
          ∫⁻ p, ENNReal.ofReal (Real.exp (g p.2 - g p.1)) ∂((stdGaussian E).prod (stdGaussian E)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Real.exp (2 * L * δ)) * ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)) :=
          mul_le_mul_right (smooth_difference hg hl) _
      _ = _ := by rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  have ht : Tendsto (fun δ : ℝ => ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8)))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (Real.exp (Real.pi ^ 2 * L ^ 2 / 8)))) := by
    have : Continuous (fun δ : ℝ =>
        ENNReal.ofReal (Real.exp (2 * L * δ + Real.pi ^ 2 * L ^ 2 / 8))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have h := this.tendsto 0
    simp only [mul_zero, zero_add] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall key)

theorem lipschitz_integrable {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    Integrable f (stdGaussian E) := by
  have h : Integrable (fun x : E => |f 0| + L * ‖x‖) (stdGaussian E) :=
    (integrable_const _).add (IsGaussian.integrable_id.norm.const_mul _)
  refine h.mono' hL.continuous.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have := hL.dist_le_mul x 0
  rw [Real.dist_eq, dist_zero_right] at this
  rw [Real.norm_eq_abs]
  have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
  linarith

/-- Gaussian concentration. The variance proxy is `π²L²/4`, in every dimension. -/
theorem gaussian_concentration {f : E → ℝ} {L : ℝ≥0} (hL : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂(stdGaussian E))
      ((Real.pi ^ 2 / 4).toNNReal * L ^ 2) (stdGaussian E) := by
  set γ := stdGaussian E
  have main {g : E → ℝ} {K : ℝ≥0} (hK : LipschitzWith K g) :
      ∫⁻ x, ENNReal.ofReal (Real.exp (g x - ∫ y, g y ∂γ)) ∂γ ≤
        ENNReal.ofReal (Real.exp (Real.pi ^ 2 * K ^ 2 / 8)) := by
    have hi := lipschitz_integrable hK
    have hm : Measurable (fun p : E × E => ENNReal.ofReal (Real.exp (g p.2 - g p.1))) := by
      have := hK.continuous
      exact (Continuous.measurable (by fun_prop)).ennreal_ofReal
    refine le_trans ?_ (difference_moment hK)
    rw [lintegral_prod_symm' _ hm]
    apply lintegral_mono
    intro x
    have := jensen_exp (μ := γ) (f := fun y => g x - g y) ((integrable_const _).sub hi)
    rwa [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul] at this
  have scaled (t : ℝ) : LipschitzWith (‖t‖₊ * L) (fun x => t * f x) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hL.dist_le_mul x y) (abs_nonneg t)
  have fin (t : ℝ) : ∫⁻ x, ENNReal.ofReal (Real.exp (t * (f x - ∫ y, f y ∂γ))) ∂γ ≤
      ENNReal.ofReal (Real.exp (((Real.pi ^ 2 / 4).toNNReal * L ^ 2 : ℝ≥0) * t ^ 2 / 2)) := by
    have h := main (scaled t)
    simp only [integral_const_mul, ← mul_sub] at h
    refine h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (le_of_eq ?_)))
    rw [NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_pow, coe_nnnorm, Real.norm_eq_abs, mul_pow, sq_abs,
      Real.coe_toNNReal _ (by positivity)]
    ring
  have hmeas (t : ℝ) : AEStronglyMeasurable (fun x => Real.exp (t * (f x - ∫ y, f y ∂γ))) γ := by
    have := hL.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hintg (t : ℝ) : Integrable (fun x => Real.exp (t * (f x - ∫ y, f y ∂γ))) γ :=
    ⟨hmeas t, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr
      ((fin t).trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hintg, fun t => ?_⟩
  have h := fin t
  rw [← ofReal_integral_eq_lintegral_ofReal (hintg t)
    (Eventually.of_forall fun x => (Real.exp_pos _).le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp h

end Projection.Law
#print axioms Projection.Law.smooth_difference
#print axioms Projection.Law.mollify
#print axioms Projection.Law.gaussian_concentration
