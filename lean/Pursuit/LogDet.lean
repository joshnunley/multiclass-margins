import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! Derivative of the log determinant along a line, and its integral. -/
open Matrix MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Scale
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_one_deriv (Y : Matrix ι ι ℝ) : HasDerivAt (fun x : ℝ => (1 + x • Y).det) Y.trace 0 := by
  have h := (det (1 + (Polynomial.X : Polynomial ℝ) • Y.map Polynomial.C)).hasDerivAt 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
  have := RingHom.map_det (Polynomial.evalRingHom x) (1 + (Polynomial.X : Polynomial ℝ) • Y.map Polynomial.C)
  simp only [Polynomial.coe_evalRingHom] at this
  show _ = Polynomial.eval x _
  rw [this]
  refine congrArg Matrix.det ?_
  ext i j
  simp only [Polynomial.coe_evalRingHom, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, Matrix.one_apply]
  split_ifs <;> simp

theorem logdet_line {X Y : Matrix ι ι ℝ} {t : ℝ} (hp : (X + t • Y).PosDef) :
    HasDerivAt (fun x : ℝ => Real.log (X + x • Y).det) ((X + t • Y)⁻¹ * Y).trace t := by
  set R := X + t • Y with hR
  have hu : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det _).mp hp.isUnit
  have h1 := det_one_deriv (R⁻¹ * Y)
  have h2 : HasDerivAt (fun x : ℝ => (1 + (x - t) • (R⁻¹ * Y)).det) (R⁻¹ * Y).trace t := by
    have := HasDerivAt.comp_sub_const t t (f := fun x : ℝ => (1 + x • (R⁻¹ * Y)).det) (by rwa [sub_self])
    exact this
  have h3 := (h2.const_mul R.det).log (by simp [hu.ne_zero])
  have e (x : ℝ) : R.det * (1 + (x - t) • (R⁻¹ * Y)).det = (X + x • Y).det := by
    rw [← det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, hR]
    congr 1; module
  simp_rw [e] at h3
  refine h3.congr_deriv ?_
  rw [← hR]
  field_simp [hu.ne_zero]

theorem inv_line_continuous {X Y : Matrix ι ι ℝ} {s : Set ℝ} (hp : ∀ t ∈ s, (X + t • Y).PosDef) :
    ContinuousOn (fun t : ℝ => (X + t • Y)⁻¹) s := by
  intro t ht
  have hu : IsUnit (X + t • Y).det := (Matrix.isUnit_iff_isUnit_det _).mp (hp t ht).isUnit
  have h1 : ContinuousAt (fun t : ℝ => (X + t • Y).det⁻¹ • (X + t • Y).adjugate) t := by
    have h2 : Continuous fun t : ℝ => X + t • Y := by fun_prop
    exact (h2.matrix_det.continuousAt.inv₀ hu.ne_zero).smul h2.matrix_adjugate.continuousAt
  refine (h1.congr (Filter.Eventually.of_forall fun x => ?_)).continuousWithinAt
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

/-- The integral of the price along a line. -/
theorem price_line {X Y : Matrix ι ι ℝ} (hp : ∀ t ∈ Set.Icc (0:ℝ) 1, (X + t • Y).PosDef) :
    ∫ t in (0:ℝ)..1, ((X + t • Y)⁻¹ * Y).trace = Real.log (X + Y).det - Real.log X.det := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (f := fun x : ℝ => Real.log (X + x • Y).det) (f' := fun t => ((X + t • Y)⁻¹ * Y).trace)
    (fun t ht => logdet_line (hp t (by rwa [Set.uIcc_of_le zero_le_one] at ht))) (by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      have hg : Continuous fun Z : Matrix ι ι ℝ => (Z * Y).trace := by fun_prop
      exact hg.comp_continuousOn (inv_line_continuous hp))
  simpa using h

end Projection.Scale
#print axioms Projection.Scale.logdet_line
#print axioms Projection.Scale.price_line
