import Pursuit.ClockLift
import Pursuit.ClockOrder
import Pursuit.PathQuantile
/-! Synchronized representation of the joint block law of a single edge. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]

structure Coupled (ν : Measure (Block ι)) where
  q : ℝ → Mat ι
  ρ : ℝ → ℝ
  law : MeasurePreserving (fun x => (q x,ρ x)) uniform ν
  path : Path q
  mono : Monotone q
  right : Right q
  pos : ∀ x, 0 ≤ q x
  cap : ∀ x, q x ≤ 1
  ancestry : Score ρ
  ordered : Monotone ρ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure (Block ι)} [IsProbabilityMeasure ν] {s u v : Ω → Block ι}

theorem ScalarData.couple (d : ScalarData μ ν s u v) (k : IsCompact ν.support)
    (cap : ∀ᵐ x ∂ν, x.1 ≤ 1) : Nonempty (Coupled ν) := by
  have cr : Continuous (rankValue (ι:=ι)) :=
    ((Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional.comp continuous_fst).add
      continuous_snd
  have full : ∀ᵐ z ∂ν, z ∈ ν.support := Measure.support_mem_ae
  obtain ⟨b⟩ := lift_exists k full cr d.unique
  have ord : Monotone b.p := fun x y h => (d.decode (b.inside x) (b.inside y)).mp (b.mono h)
  have fc := continuous_fst (X:=Mat ι) (Y:=ℝ)
  have sc := continuous_snd (X:=Mat ι) (Y:=ℝ)
  have m := b.law.measurable
  have c (x) := (b.right x).mono Ioi_subset_Ici_self
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn fc.continuousOn
  let _ : OrderClosedTopology (Mat ι) := cone_closed
  have hu : ν.support ⊆ {x : Block ι | x.1 ≤ 1} :=
    Measure.support_subset_of_isClosed (isClosed_le fc continuous_const) cap
  exact ⟨⟨Prod.fst ∘ b.p,Prod.snd ∘ b.p,b.law,
    ⟨(fc.measurable.comp m).stronglyMeasurable,|C|,abs_nonneg _,fun x _ =>
      (hC _ (b.inside x)).trans (le_abs_self _)⟩,
    fun _ _ h => (ord h).1,fun x _ => (fc.tendsto _).comp (c x).tendsto,
    fun x => powers_support d.pos (b.inside x),fun x => hu (b.inside x),
    ⟨sc.measurable.comp m,fun _ _ _ _ h => (ord h).2,
      fun x _ => (sc.tendsto _).comp (c x).tendsto⟩,
    fun _ _ h => (ord h).2⟩⟩

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] [IsProbabilityMeasure ν] in
theorem Coupled.fixed (d : Coupled ν) {ρ : ℝ → ℝ} (h : Score ρ)
    (m : ν.map Prod.snd = uniform.map ρ) : EqOn d.ρ ρ (Ico 0 1) := by
  have e := m
  rw [← d.law.map_eq, Measure.map_map measurable_snd d.law.measurable] at e
  change uniform.map d.ρ = uniform.map ρ at e
  exact fun _ ht => le_antisymm (h.ordered d.ancestry e.symm ht) (d.ancestry.ordered h e ht)

end Projection.Clock
#print axioms Projection.Clock.ScalarData.couple
#print axioms Projection.Clock.Coupled.fixed
