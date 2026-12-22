import Pursuit.SignGrid
import Pursuit.ClockBound
/-! One set of grid data for every requested moment, including the
restoration tests. All rounded depth laws are derived. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Ordered Projection.Replica Projection.Cascade
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o r : Old ι} {v : UniformGG} {c : ℝ} {M : ℕ → Model c}
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {m k : ℕ}
    {F : ∀ n, (a n).Test m} {G : ∀ n, (M n).system.Test m} {d : Sequence M}

structure Data (d : Sequence M) (o : Old ι) (v : UniformGG)
    {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {m : ℕ}
    (F : ∀ n, (a n).Test m) (G : ∀ n, (M n).system.Test m) (k : ℕ) where
  channel : Channel
  f : channel.Test
  left : ∀ n, System.Encoding (s:=a n) ((a n).block (F n) k) f
  right : ∀ n, System.Encoding (s:=(M n).system) ((M n).system.block (G n) k) f
  count : ℕ
  order : Layout (Fin m ⊕ Fin k) count
  pad : Block ι
  out : Readout o v pad count d.grid channel.K
  selected : ∀ h : channel.K → ℝ, Continuous h →
    Tendsto (fun n => ∫ x, h ((left n).data x) ∂(a n).past (Fin m ⊕ Fin k)) atTop
      (𝓝 (∫ w, h (out.out (o.finite pad count w)) ∂o.μ))
  decode : ∀ n, (right n).data =ᵐ[(M n).system.past (Fin m ⊕ Fin k)]
    out.out ∘ (d.step n).read o pad order

def Data.fixed (z : Data d o v (a:=a) F G k) :
    Fixed o v (a:=a) (b:=fun n => (M n).system) F G k where
  c := z.channel
  f := z.f
  left := z.left
  right := z.right
  count := z.count
  pad := z.pad
  grid := d.grid
  refining := d.shrinking
  out := z.out
  selected := z.selected
  tree n := (d.step n).read o z.pad z.order
  measurable n := (d.step n).read_meas o z.pad z.order
  depth_law n := (d.step n).depth_law o v z.pad (d.marked n) z.order
  data := z.decode

theorem mixed {B : ℝ} (hf : ∀ n, (a n).Control (F n) B)
    (hg : ∀ n, (M n).system.Control (G n) B)
    (z : ∀ j, Data d o v (a:=a) F G j) :
    Moments (fun n => (a n).row (hf n)) (fun n => (M n).system.row (hg n)) :=
  Clock.moments hf hg (fun j => (z j).fixed)

theorem value (z : ∀ j, Data d o v (a:=a) (fun n => (a n).unitTest)
      (fun n => (M n).system.unitTest) j) :
    ∃ φ, Tendsto (fun n => logChange (a n)) atTop (𝓝 φ) ∧
      Tendsto (fun n => (M n).phi) atTop (𝓝 φ) :=
  Clock.channel M (fun j => (z j).fixed)

theorem same (X : ∀ n, (a n).Worlds → (Fin 2 → (a n).Seed) → Mat ι)
    (meas : ∀ n, StronglyMeasurable (Function.uncurry (X n)))
    (full : ∀ g : Mat ι → ℝ, Continuous g → (∃ B, ∀ x, ‖g x‖ ≤ B) →
      Tendsto (fun n => Gibbs (a n) (m:=2) (fun w z => g (X n w z)))
        atTop (𝓝 (∫ x, g x.1 ∂r.ν)))
    (z : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ) j, Data d o v (a:=a)
      (fun n w y => f (probe L (X n w y)))
      (fun n => (M n).depthTest (d.step n).depth
        (fun e => f (probe L ((d.step n).edge o e)))) j) :
    EqOn o.result.q r.result.q (Ico 0 1) := by
  let y : Restored o r v a M := ⟨d.bare o v,X,meas,full,fun L f j => (z L f j).fixed⟩
  exact y.same

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Data.fixed
#print axioms Projection.Clock.Sign.mixed
#print axioms Projection.Clock.Sign.value
#print axioms Projection.Clock.Sign.same
