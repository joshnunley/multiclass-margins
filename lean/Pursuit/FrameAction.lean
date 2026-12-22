import Pursuit.FrameDiv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Rotation
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n]

def turn (i j : n) (t : ℝ) := exp (t • K i j)

theorem turn_zero (i j : n) : turn i j 0 = 1 := by rw [turn,zero_smul,exp_zero]

theorem reverse (i j : n) (t : ℝ) : (turn i j t)ᵀ = exp (t • (-K i j)) := by
  rw [turn,← exp_transpose,transpose_smul,skew]

theorem orthogonal (i j : n) (t : ℝ) :
    turn i j t * (turn i j t)ᵀ = 1 ∧ (turn i j t)ᵀ * turn i j t = 1 := by
  have h : turn i j t * (turn i j t)ᵀ = 1 := by
    rw [reverse,smul_neg,turn,← Matrix.exp_add_of_commute (t • K i j) (-(t • K i j)) (Commute.refl _).neg_right,
      add_neg_cancel,exp_zero]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem turn_deriv (i j : n) : HasDerivAt (turn i j) (K i j) (0:ℝ) ∧
    HasDerivAt (fun t => (turn i j t)ᵀ) (-K i j) (0:ℝ) := by
  simp_rw [reverse]
  constructor
  · unfold turn
    simpa using hasDerivAt_exp_smul_const (K i j) (0:ℝ)
  · simpa using hasDerivAt_exp_smul_const (-K i j) (0:ℝ)

theorem transported (U V : Matrix n r ℝ) (i j : n) (t : ℝ) :
    coef (turn i j t * U) V =
      turn i j t * normal U * (turn i j t)ᵀ * (V * Uᵀ) * (turn i j t)ᵀ := by
  have e : normal (turn i j t * U) = turn i j t * normal U * (turn i j t)ᵀ := by
    rw [normal,normal,transpose_mul,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,
      (orthogonal i j t).1]
    simp only [Matrix.mul_assoc]
  rw [coef,e,transpose_mul]
  simp only [Matrix.mul_assoc]

theorem coef_deriv (U V : Matrix n r ℝ) (i j : n) :
    HasDerivAt (fun t => coef (turn i j t * U) V) (dc U V i j) (0:ℝ) := by
  obtain ⟨h,k⟩ := turn_deriv i j
  have hp := ((h.mul (hasDerivAt_const (0:ℝ) (normal U))).mul k).mul (hasDerivAt_const (0:ℝ) (V * Uᵀ))
  have e := hp.mul k
  simp_rw [transported]
  refine e.congr_deriv ?_
  simp only [turn_zero,transpose_one,Pi.mul_apply,Matrix.mul_one,Matrix.one_mul,dc,coef,mul_zero,add_zero,
    Matrix.add_mul,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  abel

theorem entry_deriv (U V : Matrix n r ℝ) (i j : n) :
    HasDerivAt (fun t => coef (turn i j t * U) V i j) (dc U V i j i j) (0:ℝ) :=
  (Matrix.entryLinearMap ℝ ℝ (m:=n) (n:=n) i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    _ (coef_deriv U V i j)

end Projection.Rotation
#print axioms Projection.Rotation.orthogonal
#print axioms Projection.Rotation.coef_deriv
#print axioms Projection.Rotation.entry_deriv
