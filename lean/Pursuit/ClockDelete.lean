import Pursuit.ClockBare
import Pursuit.ClockCompare
/-! Restore the overlap of the physical system and identify the two
paths. The deleted side starts from the exact bare rounded-edge law.
The full side only supplies weak convergence to its own selected law. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered Projection.Replica
open Projection.Cascade Projection.Cascade.Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o r : Old ι} {c : ℝ} {m : ℕ → Model c} {v : UniformGG}
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)}

structure Restored (o r : Old ι) (v : UniformGG)
    (a : ℕ → System (Real.exp (-c)) (Real.exp c)) (m : ℕ → Model c) where
  bare : Bare o m
  X : ∀ n, (a n).Worlds → (Fin 2 → (a n).Seed) → Mat ι
  meas : ∀ n, StronglyMeasurable (Function.uncurry (X n))
  full : ∀ g : Mat ι → ℝ, Continuous g → (∃ B, ∀ x, ‖g x‖ ≤ B) →
    Tendsto (fun n => Gibbs (a n) (m:=2) (fun w z => g (X n w z)))
      atTop (𝓝 (∫ x, g x.1 ∂r.ν))
  blocks : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ) j,
    Fixed o v (a:=a) (b:=fun n => (m n).system)
      (fun n z x => f (probe L (X n z x)))
      (fun n => (m n).depthTest (bare.depth n) (fun e => f (probe L (bare.grid n e)))) j

def Restored.data (d : Restored o r v a m) :
    Deletion a m o.result.q r.result.q where
  depth := d.bare.depth
  legal := d.bare.legal
  grid := d.bare.grid
  overlap := d.X
  meas := d.meas
  comparison := fun L f j => (d.blocks L f j).comparison
  deleted := d.bare.limit
  restored := by
    intro L f
    have hp : Continuous (probe L) :=
      (continuous_const.mul (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional).add L.continuous
    have h := d.full (f ∘ probe L) (f.continuous.comp hp) ⟨‖f‖,fun _ => f.norm_coe_le_norm _⟩
    have eq := integral_map (μ:=uniform) r.result.law.measurable.aemeasurable
      (((f.continuous.comp hp).comp (continuous_fst (Y:=ℝ))).aestronglyMeasurable)
    rw [r.result.law.map_eq] at eq
    rw [← show (∫ x, f (probe L x.1) ∂r.ν) = moment r.result.q L f from eq]
    exact h

theorem Restored.same (d : Restored o r v a m) :
    EqOn o.result.q r.result.q (Ico 0 1) :=
  d.data.identify o.result.path (o.result.mono.monotoneOn _) o.result.right
    r.result.path (r.result.mono.monotoneOn _) r.result.right

end Projection.Clock
#print axioms Projection.Clock.Restored.same
