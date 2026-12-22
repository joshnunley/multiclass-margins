import Pursuit.ClockRefine
/-! Input data for one selected limit of old arrays and a reference
continuous clock. The two objects need not share a probability space. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered

structure UniformGG where
  Ψ : Type
  [ms : MeasurableSpace Ψ]
  σ : Measure Ψ
  [prob : IsProbabilityMeasure σ]
  V : Ψ → Table
  edge : ∀ i j : ℕ, i ≠ j → MeasurePreserving (fun w => V w i j) σ uniform
  gg : GG σ V uniform 1

attribute [instance] UniformGG.ms UniformGG.prob

structure Old (ι : Type) [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)] where
  Ω : Type
  [ms : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  R : Ω → ℕ → ℕ → Block ι
  ν : Measure (Block ι)
  [joint : IsProbabilityMeasure ν]
  edge : ∀ i j : ℕ, i ≠ j → MeasurePreserving (fun w => R w i j) μ ν
  compact : IsCompact ν.support
  contraction : ∀ x, ∀ᵐ z ∂ν, quad x z.1 ≤ quad x 1
  scalar : ScalarData μ ν (fun w => R w 0 1) (fun w => R w 0 2) (fun w => R w 1 2)
  c : ℝ
  bound : ∀ᵐ z ∂ν, rankValue z ≤ c
  gg : GG μ (scored R c) (ν.map rankValue) c

attribute [instance] Old.ms Old.prob Old.joint
abbrev Panel (ι : Type) (m : ℕ) := Fin (m+1) × Fin (m+1) → Block ι

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    (o : Old ι) (u : UniformGG) (p : Block ι) (m : ℕ)

omit [BorelSpace (Mat ι)] in
theorem Old.cap : ∀ᵐ z ∂o.ν, z.1 ≤ 1 := by
  have a : ∀ᵐ z ∂o.ν, z ∈ o.ν.support := Measure.support_mem_ae
  filter_upwards [a] with z hz
  apply quad_le (powers_support o.scalar.pos hz) zero_le_one
  intro x
  have c : Continuous (fun z : Block ι => quad x z.1) :=
    continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)
  exact Measure.support_subset_of_isClosed (isClosed_le c continuous_const) (o.contraction x) hz

def Old.result : Coupled o.ν := Classical.choice (o.scalar.couple o.compact o.cap)
def Old.finite : o.Ω → Panel ι m := mask o.R p (m+1)
def Old.round (b : ℝ → ℝ) : u.Ψ → Panel ι m :=
  mask (fun w i j => o.result.pathAt (b (u.V w i j))) p (m+1)

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem Old.finite_meas : Measurable (o.finite p m) := by
  apply measurable_pi_iff.mpr
  intro z
  by_cases h : z.1 = z.2
  · simp [finite,mask,h]
  simpa [finite,mask,h] using
    (o.edge z.1 z.2 (fun e => h (Fin.ext e))).measurable

theorem Old.round_meas {b : ℝ → ℝ} (h : Measurable b) : Measurable (o.round u p m b) := by
  apply measurable_pi_iff.mpr
  intro z
  by_cases e : z.1 = z.2
  · simp [round,mask,e]
  simp only [round,mask,if_neg e]
  exact o.result.law.measurable.comp (h.comp
    (u.edge z.1 z.2 (fun he => e (Fin.ext he))).measurable)

theorem Old.synchronized :
    o.μ.map (o.finite p m) = u.σ.map (o.round u p m id) :=
  o.result.law_eq o.edge u.edge o.gg u.gg o.bound p m

theorem Old.refines {b : ℕ → ℝ → ℝ} (r : Refine b) :
    ∀ᵐ w ∂u.σ, Tendsto (fun n => o.round u p m (b n) w) atTop (𝓝 (o.round u p m id w)) :=
  o.result.finite r u.edge p (m+1)

end Projection.Clock
#print axioms Projection.Clock.Old.cap
#print axioms Projection.Clock.Old.synchronized
#print axioms Projection.Clock.Old.refines
