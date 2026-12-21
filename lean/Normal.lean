import Trial
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-! Geometric part of the two wall estimates. The variational
inequality is the only projection property in this file. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Multi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projection (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  feasible : Set E
  P : E → E
  mem : ∀ z, P z ∈ feasible
  normal : ∀ z, ∀ y ∈ feasible, 0 ≤ ⟪P z-z,y-P z⟫

namespace Projection
variable (A : Projection E)

def R (z : E) := A.P z-z

theorem pair (z w : E) : ⟪A.R z-A.R w,A.P z-A.P w⟫ ≤ 0 := by
  have h := A.normal z _ (A.mem w)
  have g := A.normal w _ (A.mem z)
  rw [← neg_sub (A.P z) (A.P w), inner_neg_right] at h
  rw [R,R,inner_sub_left]
  linarith

theorem firm (z w : E) :
    ‖A.R z-A.R w‖^2 + ‖A.P z-A.P w‖^2 ≤ ‖z-w‖^2 := by
  have h : z-w=(A.P z-A.P w)-(A.R z-A.R w) := by unfold R; abel
  rw [h,norm_sub_sq_real (A.P z-A.P w) (A.R z-A.R w),real_inner_comm]
  linarith [A.pair z w]

theorem lipR (z w : E) : ‖A.R z-A.R w‖ ≤ ‖z-w‖ :=
  le_of_sq_le_sq (by linarith [A.firm z w,sq_nonneg ‖A.P z-A.P w‖]) (norm_nonneg _)

theorem lipP (z w : E) : ‖A.P z-A.P w‖ ≤ ‖z-w‖ :=
  le_of_sq_le_sq (by linarith [A.firm z w,sq_nonneg ‖A.R z-A.R w‖]) (norm_nonneg _)

/-- Remove the linear term tangent to the current face. -/
theorem cross (z w u : E) (tangent : ⟪A.R z,u⟫ = 0) :
    0 ≤ ⟪A.R z,A.P w-A.P z-u⟫ ∧ ⟪A.R z,A.P w-A.P z-u⟫ ≤ ‖w-z‖^2 := by
  rw [inner_sub_right,tangent,sub_zero]
  refine ⟨A.normal _ _ (A.mem _),?_⟩
  have hn : 0 ≤ ⟪A.R w,A.P z-A.P w⟫ := A.normal _ _ (A.mem _)
  rw [← neg_sub (A.P w) (A.P z),inner_neg_right] at hn
  have bound := (le_abs_self _).trans (abs_real_inner_le_norm (A.R z-A.R w) (A.P w-A.P z))
  rw [inner_sub_left] at bound
  rw [← neg_sub (A.R w) (A.R z),norm_neg] at bound
  have aux := mul_le_mul (A.lipR w z) (A.lipP w z) (norm_nonneg _) (norm_nonneg _)
  linarith

theorem remainder (z w u : E) (hu : ‖u‖ ≤ ‖w-z‖) :
    ‖A.P w-A.P z-u‖ ≤ 2*‖w-z‖ := by
  linarith [norm_sub_le (A.P w-A.P z) u,A.lipP w z]

end Projection
end Multi
#print axioms Multi.Projection.firm
#print axioms Multi.Projection.lipR
#print axioms Multi.Projection.lipP
#print axioms Multi.Projection.cross
#print axioms Multi.Projection.remainder
