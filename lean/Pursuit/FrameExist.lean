import Pursuit.LargerLaw
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
/-! **A rotation invariant law on frames.** It is the law of fixed columns of a random orthogonal
matrix. -/
open MeasureTheory Set Filter Matrix
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Rotation

theorem turn_mul {d : ℕ} (O : unitary (Matrix (Fin d) (Fin d) ℝ)) : (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * O = 1 := by
  have h := (Unitary.mem_iff.mp O.2).1
  rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h

theorem turn_mem {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (h : Rᵀ * R = 1) : R ∈ unitary (Matrix (Fin d) (Fin d) ℝ) := by
  rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact ⟨h, mul_eq_one_comm.mp h⟩

/-- The orthogonal group is compact. -/
theorem turn_compact (d : ℕ) : CompactSpace (unitary (Matrix (Fin d) (Fin d) ℝ)) := by
  let _ : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) := borel _
  have _ : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := ⟨rfl⟩
  refine isCompact_iff_compactSpace.mp ?_
  have e : ((unitary (Matrix (Fin d) (Fin d) ℝ) : Submonoid (Matrix (Fin d) (Fin d) ℝ)) : Set (Matrix (Fin d) (Fin d) ℝ)) = {R : Matrix (Fin d) (Fin d) ℝ | Rᵀ * R = 1} := by
    ext R
    exact ⟨fun h => turn_mul ⟨R, h⟩, turn_mem⟩
  rw [e]
  exact frames_compact

variable {r d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

/-- **There is an invariant law** when the dimension is at least the number of columns. -/
theorem exists_invariant (h : r ≤ d) : ∃ σ : Measure (Matrix (Fin d) (Fin r) ℝ), IsProbabilityMeasure σ ∧ Invariant σ := by
  let _ : MeasurableSpace (unitary (Matrix (Fin d) (Fin d) ℝ)) := borel _
  have _ : BorelSpace (unitary (Matrix (Fin d) (Fin d) ℝ)) := ⟨rfl⟩
  have _ := turn_compact d
  let μ : Measure (unitary (Matrix (Fin d) (Fin d) ℝ)) := Measure.haarMeasure ⊤
  have pμ : IsProbabilityMeasure μ := ⟨by simpa [μ] using Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (unitary (Matrix (Fin d) (Fin d) ℝ))))⟩
  let J : Matrix (Fin d) (Fin r) ℝ := of fun a j => if a = Fin.castLE h j then 1 else 0
  have hJ : Jᵀ * J = 1 := by
    ext i j
    simp only [mul_apply, transpose_apply, J, of_apply, one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.castLE_inj]
  let c : unitary (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin r) ℝ := fun O => O.1 * J
  have cc : Continuous c := continuous_subtype_val.matrix_mul continuous_const
  refine ⟨μ.map c, Measure.isProbabilityMeasure_map cc.measurable.aemeasurable, ?_, fun R hR => ?_⟩
  · refine (ae_map_iff cc.measurable.aemeasurable frames_compact.isClosed.measurableSet).mpr (Eventually.of_forall fun O => ?_)
    change (O.1 * J)ᵀ * (O.1 * J) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ O.1, turn_mul, Matrix.one_mul, hJ]
  · have cR : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => R * U := continuous_const.matrix_mul continuous_id
    refine ⟨cR.measurable, ?_⟩
    have e : (fun U : Matrix (Fin d) (Fin r) ℝ => R * U) ∘ c = c ∘ fun O => ⟨R, turn_mem hR⟩ * O := by
      funext O
      exact (Matrix.mul_assoc R O.1 J).symm
    rw [Measure.map_map cR.measurable cc.measurable, e, ← Measure.map_map cc.measurable (measurable_const_mul _), map_mul_left_eq_self]
end Projection.Rotation

namespace Projection.Gibbs
variable {r d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

/-- An invariant law on matrices as a law of states. -/
theorem exists_state {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (inv : Rotation.Invariant σ) :
    ∃ ρ : Measure (St d (Fin r)), IsProbabilityMeasure ρ ∧ ρ.map fr = σ := by
  have e := fr_embed (N := d) (r := Fin r)
  have full : ∀ᵐ U ∂σ, U ∈ range (fr (N := d) (r := Fin r)) := inv.frame.mono fun U hU => ⟨St.mk U hU, rfl⟩
  have m : (σ.comap fr).map fr = σ := by
    rw [e.map_comap, Measure.restrict_eq_self_of_ae_mem full]
  refine ⟨σ.comap fr, ⟨?_⟩, m⟩
  have a := congrArg (fun τ : Measure (Matrix (Fin d) (Fin r) ℝ) => τ univ) m
  simp only [Measure.map_apply e.measurable MeasurableSet.univ, preimage_univ, measure_univ] at a
  exact a

/-- The invariant law of the states is unique. -/
theorem state_unique {ρ ρ' : Measure (St d (Fin r))} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] (h : Rotation.Invariant (ρ.map fr)) (h' : Rotation.Invariant (ρ'.map fr)) : ρ = ρ' := by
  have e := fr_embed (N := d) (r := Fin r)
  have : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  have p := Measure.isProbabilityMeasure_map (μ := ρ) e.measurable.aemeasurable
  have p' := Measure.isProbabilityMeasure_map (μ := ρ') e.measurable.aemeasurable
  have q := Rotation.unique h h'
  rw [← e.comap_map ρ, q, e.comap_map]
end Projection.Gibbs
#print axioms Projection.Rotation.exists_invariant
#print axioms Projection.Gibbs.exists_state
#print axioms Projection.Gibbs.state_unique
