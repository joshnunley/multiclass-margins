import Pursuit.MarchTangent
import Pursuit.PriceComparison
import Pursuit.ClockEnd
/-! **The limit paths support each other, and the sign of the derivative.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation Projection.Pressure

namespace Settled
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y]
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable {T : March r X Y} {μ : ProbabilityMeasure (Sheet (Block r))} {q p : ℝ → Mat r} {C : ∀ n, Fin (T.k n + 1) → Mat r} (Z : Settled T μ q p C)
variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]
include Z

/-- **The limit path is supported by the limit of the response.** -/
theorem pair (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (hα : 0 ≤ T.α) : ∃ L, Direct.Pair (T.mix p) q L := by
  obtain ⟨Pa, Ma, Ra, Na, -, -⟩ := Z.mix_ok hα
  have tr := Z.track
  have h := conditioned Pa tr.path score_id (fun s _ t _ (h : s = t) => by subst h; exact ⟨rfl, rfl⟩) (Z.tested t inv hα)
  obtain ⟨a₁, ha₁⟩ := Pa.limit (Ma.monotoneOn _)
  obtain ⟨q₁, hq₁⟩ := tr.path.limit (tr.mono.monotoneOn _)
  exact ⟨_, Pa, tr.path, Ra, tr.right, Ma.monotoneOn _, tr.pos 0, (price_certificate Pa.int tr.path.int (Pa.times tr.path).int Ra tr.right ha₁ hq₁ (fun t _ => tr.cap t) h).1⟩

/-- **The sign.** -/
theorem sign (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (hα : 0 ≤ T.α) (hθ : 0 < Real.sin T.θ ^ 2) {L : Mat r} (y : Direct.Pair T.a T.β L) :
    0 ≤ bil (T.α • p - T.a) (q - T.β) := by
  obtain ⟨L', x⟩ := Z.pair t inv hα
  exact Direct.sign x y hθ rfl
end Settled
end Projection.Gibbs
#print axioms Projection.Gibbs.Settled.pair
#print axioms Projection.Gibbs.Settled.sign
