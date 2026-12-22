import Simplex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
/-! The centered coordinate vectors exist, so statements about every `Simplex r` are not empty. -/
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace Multi

/-- **There are centered coordinate vectors in dimension `r`** for `r + 1` classes. -/
theorem simplex_exists (r : ℕ) : Nonempty (Simplex r) := by
  let V := EuclideanSpace ℝ (Fin (r + 1))
  let one : V := WithLp.toLp 2 fun _ => 1
  have h1 : one ≠ 0 := fun h => by
    have := congrArg (fun x : V => x 0) h
    simp [one] at this
  have : Fact (finrank ℝ V = r + 1) := ⟨by simp [V]⟩
  let H : Submodule ℝ V := (ℝ ∙ one)ᗮ
  have hH : finrank ℝ H = r := Submodule.finrank_orthogonal_span_singleton h1
  let b := (stdOrthonormalBasis ℝ H).reindex (finCongr hH)
  have hk : (0:ℝ) < (r:ℝ) + 1 := by positivity
  let w (i : Fin (r + 1)) : V := EuclideanSpace.single i 1 - (1 / ((r:ℝ) + 1)) • one
  have hone : ⟪one, one⟫ = (r:ℝ) + 1 := by
    rw [PiLp.inner_apply]; simp [one]
  have hs (i : Fin (r + 1)) : ⟪one, (EuclideanSpace.single i 1 : V)⟫ = 1 := by
    rw [PiLp.inner_apply]; simp [one]
  have hs' (i : Fin (r + 1)) : ⟪(EuclideanSpace.single i 1 : V), one⟫ = 1 := (real_inner_comm _ _).trans (hs i)
  have hw (i : Fin (r + 1)) : w i ∈ H := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right, hs, hone]
    field_simp; ring
  have he (i j : Fin (r + 1)) : ⟪(EuclideanSpace.single i 1 : V), EuclideanSpace.single j 1⟫ = if i = j then 1 else 0 := by
    rw [PiLp.inner_apply]; simp [eq_comm]
  refine ⟨⟨fun i => b.repr ⟨w i, hw i⟩, fun i j => ?_⟩⟩
  rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
  simp only [w]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, hs, hs', hone, he]
  simp only [conj_trivial]
  field_simp
  split_ifs <;> ring
end Multi
#print axioms Multi.simplex_exists
