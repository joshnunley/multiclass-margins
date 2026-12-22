import Pursuit.PriceReturn
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
/-! Turning the norm bound into the matrix lower bound on the residual
requires only real functional calculus and one congruence. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : Mat ι}

theorem contraction (h : 0 ≤ q) (u : q ≤ 1) : ‖q‖ ≤ 1 := by
  have hs := IsSelfAdjoint.of_nonneg h
  have e : cfc (id : ℝ → ℝ) q = q := cfc_id ℝ q hs
  have l := (algebraMap_le_iff_le_spectrum (R:=ℝ) (r:=0) hs).mp (by simpa using h)
  have r := (le_algebraMap_iff_spectrum_le (R:=ℝ) (r:=1) hs).mp (by simpa using u)
  conv_lhs => rw [←e]
  exact norm_cfc_le zero_le_one (fun x hx => by rw [id,Real.norm_of_nonneg (l x hx)];exact r x hx)

theorem inv_bound [Nonempty ι] {r : ℝ} (hr : 0 < r)
    (hq : q.PosDef) (hb : ‖q⁻¹‖ ≤ r) : r⁻¹ • (1 : Mat ι) ≤ q := by
  have h : q⁻¹ ≤ r • (1:Mat ι) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    apply (le_algebraMap_iff_spectrum_le (R:=ℝ)
      (IsSelfAdjoint.of_nonneg hq.inv.posSemidef.nonneg)).mpr
    exact fun x hx => (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans hb)
  let Y := CFC.sqrt q
  have e : Y*Y = q := CFC.sqrt_mul_sqrt_self q hq.posSemidef.nonneg
  have a : Y*q⁻¹*Y = 1 := by
    apply hq.isUnit.mul_right_cancel
    conv_lhs => arg 2; rw [←e]
    rw [←Matrix.mul_assoc,Matrix.mul_assoc (Y*q⁻¹),e,Matrix.mul_assoc Y q⁻¹,
      Matrix.nonsing_inv_mul q ((Matrix.isUnit_iff_isUnit_det q).mp hq.isUnit),mul_one,e,one_mul]
  have s : star Y = Y := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg q)
  have b := star_left_conjugate_le_conjugate h Y
  rw [s,a,Matrix.mul_smul,mul_one,Matrix.smul_mul,e] at b
  have h' := smul_le_smul_of_nonneg_left b (inv_nonneg.mpr hr.le)
  rwa [inv_smul_smul₀ hr.ne'] at h'

end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.contraction
#print axioms Projection.Pressure.Direct.inv_bound
