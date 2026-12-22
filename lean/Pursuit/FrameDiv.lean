import Pursuit.Tangent
/-! The horizontal divergence by summing infinitesimal left rotations.
Frames use unit columns. V represents the second frame times a test matrix. -/
open Matrix
noncomputable section
namespace Projection.Rotation
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

def K (i j : n) : Mat n := single i j (1:ℝ) - single j i (1:ℝ)
omit [Fintype n] in
theorem skew (i j : n) : (K i j)ᵀ = -K i j := by
  rw [K,transpose_sub,transpose_single,transpose_single,neg_sub]

theorem basis (C : Mat n) : (∑ i, ∑ j, C i j • K i j) = C - Cᵀ := by
  ext i j
  simp [K,smul_sub,Matrix.smul_single,Matrix.sum_apply,Matrix.single_apply,
    Finset.sum_sub_distrib,ite_and]

theorem sandwich (P B : Mat n) (i j : n) :
    (P*K i j*B) i j = P i i * B j j - P i j * B i j := by
  simp [K,Matrix.mul_sub,sub_mul,Finset.sum_sub_distrib,Matrix.mul_apply,Matrix.single_apply,
    ite_and,mul_ite,ite_mul]

theorem contraction (P B : Mat n) :
    (∑ i : n, ∑ j : n, (P*K i j*B) i j) = trace P * trace B - trace (Pᵀ * B) := by
  simp only [sandwich,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i j => P i j * B i j)]
  simp [Matrix.trace,Matrix.mul_apply]

def normal (U : Matrix n r ℝ) : Mat n := 1 - U * Uᵀ
def coef (U V : Matrix n r ℝ) := normal U * (V * Uᵀ)
def dc (U V : Matrix n r ℝ) (i j : n) :=
  K i j * coef U V - coef U V * K i j - normal U * K i j * (V * Uᵀ)

omit [DecidableEq r] in
theorem coef_eq (U V : Matrix n r ℝ) : coef U V = horizontal U V * Uᵀ := by
  rw [coef,horizontal,normal,Matrix.mul_assoc]

theorem span (U V : Matrix n r ℝ) (hu : Uᵀ * U = 1) :
    (∑ i, ∑ j, coef U V i j • (K i j * U)) = horizontal U V := by
  simp only [←Matrix.smul_mul,←Matrix.sum_mul]
  have e : (horizontal U V)ᵀ * U = 0 := by
    rw [← transpose_transpose U,← transpose_mul,transpose_transpose,vanish _ _ hu,transpose_zero]
  rw [basis,coef_eq,Matrix.sub_mul,Matrix.mul_assoc,hu,Matrix.mul_one,transpose_mul,
    transpose_transpose,Matrix.mul_assoc,e,Matrix.mul_zero,sub_zero]

theorem divergence (U V : Matrix n r ℝ) (hu : Uᵀ * U = 1) :
    (∑ i, ∑ j, dc U V i j i j) =
      -((Fintype.card n : ℝ) - Fintype.card r) * trace (Uᵀ * V) := by
  have e : (normal U)ᵀ = normal U := by
    rw [normal,transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have h : trace (normal U) = (Fintype.card n:ℝ) - Fintype.card r := by
    rw [normal,trace_sub,trace_one,trace_mul_comm,hu,trace_one]
  have z : trace (normal U * (V * Uᵀ)) = 0 := by
    rw [←Matrix.mul_assoc,trace_mul_comm]
    exact congrArg trace (vanish U V hu) |>.trans (trace_zero _ _)
  have l := contraction (1:Mat n) (coef U V)
  have r' := contraction (coef U V) (1:Mat n)
  simp only [Matrix.one_mul,Matrix.mul_one,transpose_one,trace_transpose] at l r'
  simp only [dc,Matrix.sub_apply,Finset.sum_sub_distrib]
  rw [l,r',contraction,e,h,z,trace_mul_comm V]
  ring

end Projection.Rotation
#print axioms Projection.Rotation.basis
#print axioms Projection.Rotation.contraction
#print axioms Projection.Rotation.span
#print axioms Projection.Rotation.divergence
