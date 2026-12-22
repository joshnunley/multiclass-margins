import Pursuit.ClockReadout
import Pursuit.Insertion
/-! One old-array limit and an exact finite law for each rounded
reference tree suffice for the fixed mixed moments. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered Projection.Replica
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o : Old ι} {u : UniformGG} {l r : ℝ} {m k : ℕ} {a b : ℕ → System l r}
    {F : ∀ n, (a n).Test m} {G : ∀ n, (b n).Test m}

structure Fixed (o : Old ι) (u : UniformGG) {l r : ℝ} {m : ℕ} {a b : ℕ → System l r}
    (F : ∀ n, (a n).Test m) (G : ∀ n, (b n).Test m) (k : ℕ) where
  c : Channel
  f : c.Test
  left : ∀ n, System.Encoding (s:=a n) ((a n).block (F n) k) f
  right : ∀ n, System.Encoding (s:=b n) ((b n).block (G n) k) f
  count : ℕ
  pad : Block ι
  grid : ℕ → ℝ → ℝ
  refining : Refine grid
  out : Readout o u pad count grid c.K
  selected : ∀ h : c.K → ℝ, Continuous h →
    Tendsto (fun n => ∫ x, h ((left n).data x) ∂(a n).past (Fin m ⊕ Fin k)) atTop
      (𝓝 (∫ w, h (out.out (o.finite pad count w)) ∂o.μ))
  tree : ∀ n, (b n).Past (Fin m ⊕ Fin k) → Panel ι count
  measurable : ∀ n, Measurable (tree n)
  depth_law : ∀ n, ((b n).past (Fin m ⊕ Fin k)).map (tree n) =
    u.σ.map (o.round u pad count (grid n))
  data : ∀ n, (right n).data =ᵐ[(b n).past (Fin m ⊕ Fin k)] out.out ∘ tree n

def Fixed.comparison (d : Fixed o u (a:=a) (b:=b) F G k) :
    Comparison (a:=a) (b:=b) F G k where
  c := d.c
  f := d.f
  left := d.left
  right := d.right
  weak := by
    intro h hc
    refine ⟨_,d.selected h hc,(d.out.limit d.refining hc).congr' ?_⟩
    have hm := d.out.meas h hc
    refine Eventually.of_forall fun n => ?_
    exact (integral_map
      (o.round_meas u d.pad d.count (d.refining.meas n)).aemeasurable
      hm.aestronglyMeasurable).symm.trans ((congrArg
      (fun μ => ∫ z, (h ∘ d.out.out) z ∂μ) (d.depth_law n).symm).trans
      ((integral_map (d.measurable n).aemeasurable hm.aestronglyMeasurable).trans
        (integral_congr_ae ((d.data n).mono fun _ e => congrArg h e.symm))))

theorem moments {B : ℝ} (hf : ∀ n, (a n).Control (F n) B)
    (hg : ∀ n, (b n).Control (G n) B)
    (d : ∀ k, Fixed o u (a:=a) (b:=b) F G k) :
    Moments (fun n => (a n).row (hf n)) (fun n => (b n).row (hg n)) :=
  finite_moments hf hg (fun k => (d k).comparison)

end Projection.Clock
#print axioms Projection.Clock.Fixed.comparison
#print axioms Projection.Clock.moments
