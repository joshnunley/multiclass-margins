import Pursuit.LeafInvariant
import Pursuit.Posterior
import Pursuit.PathIdentify
/-! To compare limiting spin paths it suffices to compare bounded
depth lookups on the unweighted tree with the full restored tests. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Replica
open Projection.Cascade Projection.Cascade.Model Projection.Observation Projection.Ordered

theorem System.bounded {l u B : ℝ} {s : System l u} {k : ℕ} {F : s.Test k}
    (hm : Measurable (Function.uncurry F)) (hb : ∀ z x, ‖F z x‖ ≤ B) : s.Control F B := by
  have hi := Integrable.of_bound (μ:=s.noise.prod (copies s.base (Fin k)))
    hm.aestronglyMeasurable B (Eventually.of_forall fun z => hb z.1 z.2)
  exact ⟨hi,by simpa using integral_mono hi.norm (integrable_const B) (fun z => hb z.1 z.2)⟩

variable {c : ℝ} {k : ℕ} {a : ℕ → System (Real.exp (-c)) (Real.exp c)}
    {m : ℕ → Model c} {F : ∀ n, (a n).Test k} {G : ℕ → Depths k → ℝ}
    {ℓ : ∀ n, (m n).J → (m n).J → ℕ}

theorem depth_meas (v : Model c) (L : v.J → v.J → ℕ) (H : Depths k → ℝ) :
    Measurable (Function.uncurry (v.depthTest L H)) := by
  have h : Measurable (fun z : v.system.Sample k => fun i =>
      v.draw.pick z.1.1 (z.2 i).1) := measurable_pi_lambda _ fun i =>
    v.draw.meas.comp (measurable_fst.fst.prodMk ((measurable_pi_apply i).comp measurable_snd).fst)
  exact (measurable_of_countable (fun x => H (v.array L x))).comp h

theorem compare_depth {B r : ℝ} (hB : 0 < B) (hf : ∀ n, (a n).Control (F n) B)
    (hg : ∀ n x, ‖G n x‖ ≤ B)
    (ha : ∀ n, Agrees (m n).ν (m n).d (m n).w (m n).f (ℓ n) (m n).f)
    (h : ∀ j, Comparison (a:=a) (b:=fun n => (m n).system) F
      (fun n => (m n).depthTest (ℓ n) (G n)) j)
    (ht : Tendsto (fun n => (m n).bareMean (ℓ n) (G n)) atTop (𝓝 r)) :
    Tendsto (fun n => Gibbs (a n) (F n)) atTop (𝓝 r) := by
  have hi (n) : (m n).system.Control ((m n).depthTest (ℓ n) (G n)) B :=
    System.bounded (depth_meas _ _ _) (fun _ _ => hg _ _)
  exact transfer (inserted hB hf hi h) (fun n => (m n).invariant _ _ (ha n)) ht

end Projection.Replica
#print axioms Projection.Replica.System.bounded
#print axioms Projection.Replica.depth_meas
#print axioms Projection.Replica.compare_depth
