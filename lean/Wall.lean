import Normal
/-! Price reoptimization. We count crossings on a segment extended by
twice the tilt so that even a point on the boundary is harmless. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Multi.Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (A : Projection E)

def tilted (z w : E) (b : ℝ) := A.R z + b • (A.R z-A.R w)
def affine (z w : E) (b : ℝ) :=
  A.P (z + b • (z-w)) = A.P z + b • (A.P z-A.P w)
def same (z w : E) (b : ℝ) := A.affine z w b ∧ A.affine z w (2*b)

theorem far_normal {z w y : E} {b : ℝ} (h : A.same z w b) (hy : y ∈ A.feasible) :
    0 ≤ ⟪A.tilted z w b,y-A.P z⟫ := by
  let x := z+b • (z-w)
  have he : A.R x = A.tilted z w b := by
    unfold R tilted
    rw [show A.P x = _ from h.1,R,R]
    unfold x
    module
  have hr : A.P (z+(2*b) • (z-w)) - A.P x = A.P x-A.P z := by
    rw [show A.P x = _ from h.1, h.2]
    module
  have hc : 0 ≤ ⟪A.R x,A.P (z+(2*b) • (z-w)) - A.P x⟫ := A.normal _ _ (A.mem _)
  have hd : 0 ≤ ⟪A.R x,y-A.P x⟫ := A.normal _ _ hy
  rw [hr,inner_sub_right] at hc
  rw [inner_sub_right] at hd
  rw [← he,inner_sub_right]
  linarith

theorem crossing {z w y : E} (b : ℝ) (hy : y ∈ A.feasible) :
    -(b^2*‖z-w‖^2) ≤ ‖y-A.P z‖^2 + 2*⟪y-A.P z,A.tilted z w b⟫ := by
  let e := y-A.P z
  have hn : 0 ≤ ⟪e,A.R z⟫ := by rw [real_inner_comm]; exact A.normal z _ hy
  have hh := sq_nonneg ‖e+b • (A.R z-A.R w)‖
  rw [norm_add_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hh
  have hL := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (A.lipR z w) 2) (sq_nonneg b)
  change _ ≤ ‖e‖^2+2*⟪e,A.tilted z w b⟫
  rw [tilted,inner_add_right]
  linarith

def penalty (z w : E) (b : ℝ) : ℝ := by
  classical
  exact if A.same z w b then 0 else ‖z-w‖^2

theorem saved {z w y : E} (b : ℝ) (hy : y ∈ A.feasible) :
    -(b^2 * A.penalty z w b) ≤ ‖y-A.P z‖^2 + 2*⟪y-A.P z,A.tilted z w b⟫ := by
  classical
  unfold penalty
  split
  · rename_i h
    rw [real_inner_comm]
    linarith [A.far_normal h hy,sq_nonneg ‖y-A.P z‖]
  · exact A.crossing b hy

end Multi.Projection
#print axioms Multi.Projection.far_normal
#print axioms Multi.Projection.crossing
#print axioms Multi.Projection.saved
