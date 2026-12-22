import Pursuit.ColorCanonical
import Pursuit.WeakClock
/-! The route from actual finite Poisson levels to insertion and
restoration. There is no clock, bare depth law, sign exchange trial or
posterior sign law field. Physical channel encodings and selected limits
still enter through Data. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Ordered Projection.Replica Projection.Cascade

structure Refinement {c : ℝ} (M : ℕ → Model c) where
  grid : ℕ → ℝ → ℝ
  shrink : Refine grid
  step : ∀ n, Grid (M n) (grid n)
  left : ∀ n, ∃ k, (step n).Left k

namespace Refinement
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o r : Old ι} {c : ℝ} {M : ℕ → Model c}
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {m : ℕ}
    {F : ∀ n, (a n).Test m} {G : ∀ n, (M n).system.Test m} (d : Refinement M)

def sequence : Sequence M :=
  ⟨d.grid,d.shrink,d.step,fun n => Grid.marking (d.left n).choose_spec.correct⟩

def clock := d.sequence.clock

abbrev BlockData (d : Refinement M) (o : Old ι)
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {m : ℕ}
    (F : ∀ n, (a n).Test m) (G : ∀ n, (M n).system.Test m) (k : ℕ) :=
  Data d.sequence o d.clock (a:=a) F G k

theorem moments {B : ℝ} (hf : ∀ n, (a n).Control (F n) B)
    (hg : ∀ n, (M n).system.Control (G n) B)
    (z : ∀ j, d.BlockData o (a:=a) F G j) :
    Moments (fun n => (a n).row (hf n)) (fun n => (M n).system.row (hg n)) :=
  mixed hf hg z

theorem channel (z : ∀ j, d.BlockData o (a:=a) (fun n => (a n).unitTest)
      (fun n => (M n).system.unitTest) j) :
    ∃ φ, Tendsto (fun n => logChange (a n)) atTop (𝓝 φ) ∧
      Tendsto (fun n => (M n).phi) atTop (𝓝 φ) :=
  value z

theorem restored (X : ∀ n, (a n).Worlds → (Fin 2 → (a n).Seed) → Mat ι)
    (meas : ∀ n, StronglyMeasurable (Function.uncurry (X n)))
    (full : ∀ g : Mat ι → ℝ, Continuous g → (∃ B, ∀ x, ‖g x‖ ≤ B) →
      Tendsto (fun n => Gibbs (a n) (m:=2) (fun w z => g (X n w z)))
        atTop (𝓝 (∫ x, g x.1 ∂r.ν)))
    (z : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ) j, d.BlockData o (a:=a)
      (fun n w y => f (probe L (X n w y)))
      (fun n => (M n).depthTest (d.step n).depth
        (fun e => f (probe L ((d.step n).edge o e)))) j) :
    EqOn o.result.q r.result.q (Ico 0 1) :=
  same (d:=d.sequence) (v:=d.clock) X meas full z

end Refinement
end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Refinement.sequence
#print axioms Projection.Clock.Sign.Refinement.clock
#print axioms Projection.Clock.Sign.Refinement.moments
#print axioms Projection.Clock.Sign.Refinement.channel
#print axioms Projection.Clock.Sign.Refinement.restored
