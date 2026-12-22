import Pursuit.SignExchange
import Pursuit.ClockArray
/-! Equality of every finite ordered bare array with the rounded
uniform clock. In particular the one-edge law is a conclusion. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Ordered
variable {b : ℝ → ℝ} {a : Tree (b 1)} (h : a.marked (uniform.map b))
    (hb : Monotone b) (u : UniformGG) (n : ℕ)

include h hb in
theorem Tree.law :
    (a.μ.prod (inputs (n+1))).map a.matrix = u.σ.map (panels (Clock.apply b u.V) (n+1)) := by
  have : IsProbabilityMeasure (uniform.map b) :=
    Measure.isProbabilityMeasure_map hb.measurable.aemeasurable
  have e := (Tree.marked_gg h).unique (u.gg.map hb) n
  let T := bare a.μ (n+1)
  rw [← T.map_eq,Measure.map_map a.meas T.measurable]
  exact e

include h hb u in
theorem Tree.two :
    (a.μ.prod (inputs 2)).map (fun z => a.matrix z (0,1)) = uniform.map b := by
  have e := congrArg (Measure.map (fun v : Square 2 => v (0,1))) (Tree.law h hb u 1)
  rw [Measure.map_map (measurable_pi_apply _) a.meas,
    Measure.map_map (measurable_pi_apply _) ((u.gg.map hb).meas _)] at e
  have r := u.edge 0 1 (by decide)
  exact e.trans ((Measure.map_map hb.measurable r.measurable).symm.trans
    (congrArg (Measure.map b) r.map_eq))

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] (o : Old ι) (p : Block ι)

def fill {n : ℕ} (z : Square n) (ij : Fin n × Fin n) :=
  if ij.1 = ij.2 then p else o.result.pathAt (z ij)

theorem fill_meas {n : ℕ} : Measurable (fill o p (n:=n)) := by
  apply measurable_pi_iff.mpr
  intro z
  by_cases e : z.1 = z.2
  · simp [fill,e]
  simpa only [fill,e,if_false,Coupled.pathAt,Function.comp_def] using
    o.result.law.measurable.comp (measurable_pi_apply (X:=fun _ : Fin n × Fin n => ℝ) z)

include h hb in
theorem Tree.round :
    (a.μ.prod (inputs (n+1))).map (fill o p ∘ a.matrix) =
      u.σ.map (o.round u p n b) := by
  rw [← Measure.map_map (fill_meas o p) a.meas,Tree.law h hb u n,
    Measure.map_map (fill_meas o p) ((u.gg.map hb).meas _)]
  rfl

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Tree.law
#print axioms Projection.Clock.Sign.Tree.two
#print axioms Projection.Clock.Sign.Tree.round
