import Pursuit.WeakGrid
import Pursuit.SignBridge
/-! Existence of a continuous uniform clock from the finite trees.
No independent RPC theorem on the continuum is needed here. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Cascade Weak

variable {c : ℝ} {M : ℕ → Model c} (d : Sequence M)
def Sequence.arr (n : ℕ) :=
  Clock.apply keep (d.step n).tree.array

theorem Sequence.arr_meas (n : ℕ) : Measurable (d.arr n) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_pi_lambda _ fun j => keep_mono.measurable.comp
    (measurable_edge (d.step n).tree.panels_meas i j)

def Sequence.law (n : ℕ) : ProbabilityMeasure Table :=
  ⟨(samples (d.step n).tree.μ).map (d.arr n),
    Measure.isProbabilityMeasure_map (d.arr_meas n).aemeasurable⟩

theorem Sequence.bound (n : ℕ) :
    ∀ᵐ z ∂(d.law n : Measure Table), z ∈ Icc 0 1 := by
  apply (ae_map_iff (d.arr_meas n).aemeasurable measurableSet_Icc).mpr
  exact Eventually.of_forall fun _ => ⟨fun _ _ => (keep_bound _).1,fun _ _ => (keep_bound _).2⟩

theorem Sequence.identity (n : ℕ) :
    GG (d.law n : Measure Table) id (marginal d.shrinking n) (keep (d.grid n 1)) := by
  have : IsProbabilityMeasure (uniform.map (d.grid n)) :=
    Measure.isProbabilityMeasure_map (d.shrinking.meas n).aemeasurable
  have a := (Tree.marked_gg (d.marked n)).map keep_mono
  rw [Measure.map_map keep_mono.measurable (d.shrinking.meas n)] at a
  exact a.liftLaw (d.arr_meas n)

include d in
theorem Sequence.exists_clock : Nonempty UniformGG := by
  obtain ⟨μ,φ,hφ,t⟩ := Weak.compact d.bound
  have e (k) := d.identity (φ k)
  have p := Weak.preserve t ((diagonal d.shrinking (fun n => (d.step n).mono)).comp
    hφ.tendsto_atTop) (fun k => (e k).similarity)
  have u := Weak.gg t ((edge_limit d.shrinking).comp hφ.tendsto_atTop) e p
  exact ⟨⟨Table,μ,id,u.edges,u⟩⟩

def Sequence.clock (d : Sequence M) := d.exists_clock.some

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Sequence.identity
#print axioms Projection.Clock.Sign.Sequence.exists_clock
#print axioms Projection.Clock.Sign.Sequence.clock
