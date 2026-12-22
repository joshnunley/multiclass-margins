import Pursuit.TreeField
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
/-! **Linear changes of variables for independent Gaussian variables.** A quadratic weight on a
standard Gaussian vector gives a Gaussian vector with a new mean and covariance. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {ι : Type} [Fintype ι]

/-- The density of independent standard Gaussian variables. -/
def dens (x : ι → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (x i)

theorem dens_meas : Measurable (dens (ι := ι)) := Finset.measurable_fun_prod _ fun i _ => (measurable_gaussianPDFReal 0 1).comp (measurable_pi_apply i)

theorem dens_nonneg (x : ι → ℝ) : 0 ≤ dens x := Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

theorem gauss_dens : gauss ι = volume.withDensity fun x => ENNReal.ofReal (dens x) := by
  refine Measure.pi_eq fun s hs => ?_
  have m := (dens_meas (ι := ι)).ennreal_ofReal
  have ig (i : ι) : Integrable (gaussianPDFReal 0 1) (volume.restrict (s i)) := (integrable_gaussianPDFReal 0 1).restrict
  have r : (volume : Measure (ι → ℝ)).restrict (univ.pi s) = Measure.pi fun i => volume.restrict (s i) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have it : Integrable (dens (ι := ι)) (Measure.pi fun i => volume.restrict (s i)) := Integrable.fintype_prod ig
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), r, ← ofReal_integral_eq_lintegral_ofReal it (Eventually.of_forall dens_nonneg)]
  rw [show (∫ x, dens x ∂Measure.pi fun i => volume.restrict (s i)) = ∏ i, ∫ x in s i, gaussianPDFReal 0 1 x from integral_fintype_prod_eq_prod (fun _ => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (ig i) (Eventually.of_forall fun _ => gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem dens_eq (x : ι → ℝ) : dens x = (√(2 * Real.pi))⁻¹ ^ Fintype.card ι * Real.exp (-(x ⬝ᵥ x) / 2) := by
  have e (t : ℝ) : gaussianPDFReal 0 1 t = (√(2 * Real.pi))⁻¹ * Real.exp (-(t * t) / 2) := by
    rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]; congr 2; ring
  simp only [dens, e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum]
  congr 2
  rw [dotProduct, ← Finset.sum_neg_distrib, Finset.sum_div]

variable [DecidableEq ι]

/-- **The change of variables.** -/
theorem gauss_shift {R S : Matrix ι ι ℝ} (h : S * R = 1) (m : ι → ℝ) {g : (ι → ℝ) → ℝ≥0∞} (mg : Measurable g) :
    ∫⁻ y, g y * ENNReal.ofReal (Real.exp ((y ⬝ᵥ y - (S *ᵥ (y - m)) ⬝ᵥ (S *ᵥ (y - m))) / 2)) ∂gauss ι = ENNReal.ofReal |R.det| * ∫⁻ x, g (m + R *ᵥ x) ∂gauss ι := by
  have dR : R.det ≠ 0 := by
    intro h0
    have := congrArg det h
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this
  have cS : Continuous fun y : ι → ℝ => S *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
  have cR : Continuous fun y : ι → ℝ => R *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
  have cS' : Continuous fun y : ι → ℝ => S *ᵥ (y - m) := cS.comp (continuous_id.sub continuous_const)
  have md := (dens_meas (ι := ι)).ennreal_ofReal
  let H : (ι → ℝ) → ℝ≥0∞ := fun z => g (z + m) * ENNReal.ofReal (dens (S *ᵥ z))
  have mH : Measurable H := (mg.comp (measurable_id.add_const m)).mul (md.comp cS.measurable)
  have e1 : ∫⁻ y, g y * ENNReal.ofReal (Real.exp ((y ⬝ᵥ y - (S *ᵥ (y - m)) ⬝ᵥ (S *ᵥ (y - m))) / 2)) ∂gauss ι = ∫⁻ z, H z := by
    have mq : Measurable fun y : ι → ℝ => g y * ENNReal.ofReal (Real.exp ((y ⬝ᵥ y - (S *ᵥ (y - m)) ⬝ᵥ (S *ᵥ (y - m))) / 2)) :=
      mg.mul (((continuous_id.dotProduct continuous_id).sub (cS'.dotProduct cS')).div_const 2).rexp.measurable.ennreal_ofReal
    rw [gauss_dens, lintegral_withDensity_eq_lintegral_mul _ md mq, ← lintegral_add_right_eq_self (μ := (volume : Measure (ι → ℝ))) _ m]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply, H, add_sub_cancel_right]
    rw [mul_left_comm, ← ENNReal.ofReal_mul (dens_nonneg _)]
    congr 2
    rw [dens_eq, dens_eq, mul_assoc, ← Real.exp_add]
    congr 2; ring
  have e2 : ∫⁻ x, g (m + R *ᵥ x) ∂gauss ι = ∫⁻ x, H (R *ᵥ x) := by
    have mq : Measurable fun x : ι → ℝ => g (m + R *ᵥ x) := mg.comp ((continuous_const.add cR).measurable)
    rw [gauss_dens, lintegral_withDensity_eq_lintegral_mul _ md mq]
    refine lintegral_congr fun x => ?_
    simp only [Pi.mul_apply, H]
    rw [mulVec_mulVec, h, one_mulVec, mul_comm, add_comm m]
  have e3 : ∫⁻ x, H (R *ᵥ x) = ENNReal.ofReal |R.det⁻¹| * ∫⁻ z, H z := by
    have q := Real.map_matrix_volume_pi_eq_smul_volume_pi dR
    have t : Measurable (toLin' R) := cR.measurable
    calc ∫⁻ x, H (R *ᵥ x) = ∫⁻ x, H (toLin' R x) := rfl
      _ = ∫⁻ z, H z ∂Measure.map (toLin' R) volume := (lintegral_map mH t).symm
      _ = _ := by rw [q, lintegral_smul_measure, smul_eq_mul]
  rw [e1, e2, e3, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ dR, abs_one, ENNReal.ofReal_one, one_mul]

/-- Orthogonal maps preserve the law. -/
theorem gauss_turn {R : Matrix ι ι ℝ} (h : Rᵀ * R = 1) : MeasurePreserving (fun x : ι → ℝ => R *ᵥ x) (gauss ι) (gauss ι) := by
  have cR : Continuous fun y : ι → ℝ => R *ᵥ y := Continuous.matrix_mulVec continuous_const continuous_id
  have dR : |R.det| = 1 := by
    have := congrArg det h
    rw [det_mul, det_transpose, det_one] at this
    rw [← Real.sqrt_mul_self_eq_abs, this, Real.sqrt_one]
  have h' : R * Rᵀ = 1 := mul_eq_one_comm.mp h
  have q (y : ι → ℝ) : (Rᵀ *ᵥ (y - 0)) ⬝ᵥ (Rᵀ *ᵥ (y - 0)) = y ⬝ᵥ y := by
    rw [sub_zero, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, h', one_mulVec]
  refine ⟨cR.measurable, Measure.ext fun s hs => ?_⟩
  have a := gauss_shift h 0 (g := s.indicator fun _ => 1) (measurable_const.indicator hs)
  simp only [q, sub_self, zero_div, Real.exp_zero, ENNReal.ofReal_one, mul_one, dR, one_mul, zero_add] at a
  rw [Measure.map_apply cR.measurable hs]
  rw [lintegral_indicator_const hs, one_mul] at a
  rw [a]
  have i : (fun x : ι → ℝ => s.indicator (fun _ => (1:ℝ≥0∞)) (R *ᵥ x)) = ((fun x => R *ᵥ x) ⁻¹' s).indicator fun _ => 1 := rfl
  rw [i, lintegral_indicator_const (cR.measurable hs), one_mul]
end Projection.Gibbs
#print axioms Projection.Gibbs.gauss_shift
#print axioms Projection.Gibbs.gauss_turn
