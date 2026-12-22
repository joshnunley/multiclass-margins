import Pursuit.FrameAction
import Mathlib.Analysis.Calculus.ParametricIntegral
open Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace Projection.Rotation
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

omit [DecidableEq n] [Fintype r] in
theorem frame_bound {U : Matrix n r ℝ} (h : Uᵀ * U = 1) (i : n) (j : r) : U i j ∈ Icc (-1:ℝ) 1 := by
  have e : ∑ k, U k j * U k j = 1 := by
    simpa only [Matrix.mul_apply,transpose_apply,one_apply_eq] using
      congrArg (fun M => M j j) h
  have a := Finset.single_le_sum (f:=fun k => U k j * U k j)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨by nlinarith,by nlinarith⟩

omit [DecidableEq n] [Fintype r] in
theorem bounded {f : Matrix n r ℝ → ℝ} (hf : Continuous f) :
    ∃ C, ∀ U : Matrix n r ℝ, Uᵀ * U = 1 → ‖f U‖ ≤ C := by
  have hk : IsCompact {X : n → r → ℝ | ∀ i j, X i j ∈ Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite (s:=fun _ : n => {x : r → ℝ | ∀ j, x j ∈ Icc (-1:ℝ) 1}) (fun _ =>
      isCompact_pi_infinite (s:=fun _ : r => Icc (-1:ℝ) 1) fun _ => isCompact_Icc)
  have h : Continuous (Matrix.of : (n → r → ℝ) → Matrix n r ℝ) :=
    continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hf.comp h).continuousOn
  exact ⟨C,fun U hu => hC U (frame_bound hu)⟩

omit [Fintype r] in
theorem rotated {U : Matrix n r ℝ} (h : Uᵀ * U = 1) (i j : n) (t : ℝ) :
    (turn i j t * U)ᵀ * (turn i j t * U) = 1 := by
  rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (turn i j t)ᵀ,
    (orthogonal i j t).2,Matrix.one_mul,h]

theorem velocity (U : Matrix n r ℝ) (i j : n) :
    HasDerivAt (fun t => turn i j t * U) (K i j * U) (0:ℝ) := by
  let F : Mat n →ₗ[ℝ] Matrix n r ℝ :=
    ⟨⟨fun M => M * U,fun _ _ => Matrix.add_mul _ _ _⟩,fun _ _ => Matrix.smul_mul _ _ _⟩
  exact HasFDerivAt.comp_hasDerivAt (F:=Mat n) (E:=Matrix n r ℝ) (0:ℝ)
    F.toContinuousLinearMap.hasFDerivAt (turn_deriv i j).1

def infinitesimal (D : Matrix n r ℝ → Matrix n r ℝ →L[ℝ] ℝ)
    (f : Matrix n r ℝ → ℝ) (V : Matrix n r ℝ) (i j : n) (U : Matrix n r ℝ) :=
  dc U V i j i j * f U + coef U V i j * D U (K i j * U)

theorem orbit {D : Matrix n r ℝ → Matrix n r ℝ →L[ℝ] ℝ}
    {f : Matrix n r ℝ → ℝ} (hf : ∀ U, HasFDerivAt f (D U) U)
    (U V : Matrix n r ℝ) (i j : n) (t : ℝ) :
    HasDerivAt (fun a => coef (turn i j a * U) V i j * f (turn i j a * U))
      (infinitesimal D f V i j (turn i j t * U)) t := by
  let W := turn i j t * U
  have h := (entry_deriv W V i j).mul
    (HasFDerivAt.comp_hasDerivAt (F:=Matrix n r ℝ) (E:=ℝ) (0:ℝ)
      (hf (turn i j 0 * W)) (velocity W i j))
  have a (s) : turn i j (s-t) * W = turn i j s * U := by
    unfold W turn
    rw [← Matrix.mul_assoc,← Matrix.exp_add_of_commute _ _
      (((Commute.refl (K i j)).smul_left (s-t)).smul_right t),← add_smul,sub_add_cancel]
  simp only [turn_zero,Matrix.one_mul,Function.comp_apply] at h
  rw [←sub_self t] at h
  have e := h.comp (h:=fun x => x-t) t (show HasDerivAt (fun s => s-t) 1 t by
    simpa using (hasDerivAt_id' t).sub_const t)
  simpa only [Function.comp_def,Pi.mul_apply,a,mul_one,infinitesimal] using e

end Projection.Rotation
#print axioms Projection.Rotation.bounded
#print axioms Projection.Rotation.rotated
#print axioms Projection.Rotation.velocity
#print axioms Projection.Rotation.orbit
