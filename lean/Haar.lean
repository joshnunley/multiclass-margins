import Pursuit.FrameHaar
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.UnitaryGroup
/-! The uniform law on frames exists: the image of Haar measure on the orthogonal group. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
noncomputable section
namespace Multi
variable {d r : ℕ}

theorem unitary_compact (d : ℕ) : IsCompact ((unitary (Matrix (Fin d) (Fin d) ℝ) : Submonoid _) : Set (Matrix (Fin d) (Fin d) ℝ)) := by
  have h1 : IsClosed ((unitary (Matrix (Fin d) (Fin d) ℝ) : Submonoid _) : Set (Matrix (Fin d) (Fin d) ℝ)) := by
    have e : ((unitary (Matrix (Fin d) (Fin d) ℝ) : Submonoid _) : Set (Matrix (Fin d) (Fin d) ℝ)) = {U | Uᵀ * U = 1 ∧ U * Uᵀ = 1} := by
      ext U
      simp only [SetLike.mem_coe, Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, mem_ofPred_eq]
    rw [e]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have h2 : IsCompact (Set.pi univ fun _ : Fin d => Set.pi univ fun _ : Fin d => Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h2.of_isClosed_subset h1 fun (U : Matrix (Fin d) (Fin d) ℝ) hU i _ j _ => ?_
  have h3 : Uᵀ * U = 1 := by
    have hU' : U ∈ unitary (Matrix (Fin d) (Fin d) ℝ) := hU
    have := (Unitary.mem_iff (R := Matrix (Fin d) (Fin d) ℝ).mp hU').1
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have h4 : ∑ k, U k j * U k j = 1 := by
    have := congrFun (congrFun h3 j) j
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h5 : U i j * U i j ≤ 1 := h4 ▸ Finset.single_le_sum (f := fun k => U k j * U k j) (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact ⟨by nlinarith, by nlinarith⟩

/-- **A left invariant probability law on frames.** -/
theorem haar_frame [MeasurableSpace (Matrix (Fin d) (Fin d) ℝ)] [BorelSpace (Matrix (Fin d) (Fin d) ℝ)]
    [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] (h : r ≤ d) :
    ∃ σ : Measure (Matrix (Fin d) (Fin r) ℝ), IsProbabilityMeasure σ ∧ Projection.Rotation.Invariant σ := by
  let G := unitary (Matrix (Fin d) (Fin d) ℝ)
  have : CompactSpace G := isCompact_iff_compactSpace.mp (unitary_compact d)
  let ν : Measure G := Measure.haarMeasure ⊤
  have hν : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  let E : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => if (i:ℕ) = j then 1 else 0
  have hE : Eᵀ * E = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE h a)]
    · simp [E, Matrix.one_apply, Fin.ext_iff]
    · intro i _ hi
      have : (i:ℕ) ≠ a := fun e => hi (Fin.ext e)
      simp [E, this]
    · simp
  let f : G → Matrix (Fin d) (Fin r) ℝ := fun O => (O : Matrix (Fin d) (Fin d) ℝ) * E
  have hf : Continuous f := continuous_subtype_val.matrix_mul continuous_const
  have ho (O : G) : (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * O = 1 := by
    have := (Unitary.mem_iff.mp O.2).1
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  refine ⟨ν.map f, Measure.isProbabilityMeasure_map hf.measurable.aemeasurable, ?_, fun R hR => ?_⟩
  · refine (ae_map_iff hf.measurable.aemeasurable (isClosed_eq (by fun_prop) continuous_const).measurableSet).mpr (Eventually.of_forall fun O => ?_)
    change ((O : Matrix (Fin d) (Fin d) ℝ) * E)ᵀ * ((O : Matrix (Fin d) (Fin d) ℝ) * E) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (O : Matrix (Fin d) (Fin d) ℝ) E, ho, Matrix.one_mul, hE]
  · have hRm : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => R * U := (continuous_const.matrix_mul continuous_id).measurable
    refine ⟨hRm, ?_⟩
    let g : G := ⟨R, Unitary.mem_iff.mpr (by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact ⟨hR, mul_eq_one_comm.mp hR⟩)⟩
    have e : (fun U : Matrix (Fin d) (Fin r) ℝ => R * U) ∘ f = f ∘ fun O => g * O := by
      funext O; exact (Matrix.mul_assoc _ _ _).symm
    rw [Measure.map_map hRm hf.measurable, e, ← Measure.map_map hf.measurable (measurable_const_mul g), map_mul_left_eq_self]
end Multi
#print axioms Multi.haar_frame
