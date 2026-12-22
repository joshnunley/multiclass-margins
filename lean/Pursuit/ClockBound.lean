import Pursuit.ClockThree
import Pursuit.ClockEnd
import Pursuit.ClockCompare
import Pursuit.LeafLimit
/-! Two conclusions from a selected limit and one reference clock.
For the upper bound use the full-system limit. For a row increment
use the old, deleted-system limit. Their equality is a separate step. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered Projection.Pressure
open Projection.Replica Projection.Cascade
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o : Old ι} {v : UniformGG} {a b p u y : Curves ι} {M : Mat ι}
    {α t : ℝ} {d : ℕ → ℝ}

structure Interactions (o : Old ι) (v : UniformGG) (a b p u : Curves ι)
    (α t : ℝ) (d : ℕ → ℝ) where
  path : Path a
  right : Right a
  mono : MonotoneOn a (Ico 0 1)
  flat : ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, o.result.q s = o.result.q r →
    o.result.ρ s = o.result.ρ r → a s = a r
  balance : ∀ g, Balance v.σ v.s v.a v.b a o.result.q (score o.result.q o.result.ρ) g
  interp : Interpolates t α a b p
  corr : Tendsto d atTop (𝓝 (bil (α • p - b) (o.result.q-u)))

theorem Interactions.array (i : Interactions o v a b p u α t d) :
    Nonempty (ArrayLimit b u α t d) := by
  have m := o.result.mono.monotoneOn (Ico 0 1)
  obtain ⟨x,hx⟩ := i.path.limit i.mono
  obtain ⟨z,hz⟩ := o.result.path.limit m
  have e := v.triangle.tested i.path o.result.path
    (score_ok o.result.path m o.result.right o.result.ancestry) i.balance
  exact ⟨⟨a,p,o.result.q,o.result.ρ,x,z,i.path,o.result.path,i.right,o.result.right,
    hx,hz,fun x _ => o.result.cap x,m,o.result.ancestry,i.flat,e,i.mono,o.result.pos 0,
    i.interp,i.corr⟩⟩

theorem Interactions.sign (i : Interactions o v a b p u α t d)
    (hy : Direct.Pair b y M) (hu : EqOn u y (Ico (0:ℝ) 1)) (ht : 0 < t) : Lower d 0 := by
  obtain ⟨l⟩ := i.array
  exact l.sign hy hu ht

theorem channel {c : ℝ} {s : ℕ → System (Real.exp (-c)) (Real.exp c)}
    (m : ℕ → Model c)
    (h : ∀ k, Fixed o v (a:=s) (b:=fun n => (m n).system) (fun n => (s n).unitTest)
      (fun n => (m n).system.unitTest) k) :
    ∃ φ, Tendsto (fun n => logChange (s n)) atTop (𝓝 φ) ∧
      Tendsto (fun n => (m n).phi) atTop (𝓝 φ) :=
  Model.phi_limit m (fun k => (h k).comparison)

end Projection.Clock
#print axioms Projection.Clock.Interactions.array
#print axioms Projection.Clock.Interactions.sign
#print axioms Projection.Clock.channel
