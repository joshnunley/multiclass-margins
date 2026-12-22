import Pursuit.Conditional
import Pursuit.RowCovariance
/-! Comparison with any second system, such as a sequence of refining
step cascades, from finite-array weak convergence before insertion. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Projection.Replica
variable {l u B : ℝ} {m : ℕ} {a b : ℕ → System l u}
  {F : ∀ n, (a n).Test m} {G : ∀ n, (b n).Test m}

/-- At each fixed number of replicas the old arrays on the two sides
converge weakly to the same limit. No regularity in the mark is assumed.
The array space, the test and the channel can all depend on k. -/
structure Comparison {l u : ℝ} {m : ℕ} {a b : ℕ → System l u}
    (F : ∀ n, (a n).Test m) (G : ∀ n, (b n).Test m) (k : ℕ) where
  c : Channel
  f : c.Test
  left : ∀ n, System.Encoding (s:=a n) ((a n).block (F n) k) f
  right : ∀ n, System.Encoding (s:=b n) ((b n).block (G n) k) f
  weak : ∀ h : c.K → ℝ, Continuous h →
    ∃ r : ℝ, Tendsto (fun n => ∫ x, h ((left n).data x)
      ∂(a n).past (Fin m ⊕ Fin k)) atTop (𝓝 r) ∧
      Tendsto (fun n => ∫ x, h ((right n).data x)
      ∂(b n).past (Fin m ⊕ Fin k)) atTop (𝓝 r)

theorem finite_moments
    (hf : ∀ n, (a n).Control (F n) B) (hg : ∀ n, (b n).Control (G n) B)
    (p : ∀ k, Comparison (a:=a) (b:=b) F G k) :
    Moments (fun n => (a n).row (hf n)) (fun n => (b n).row (hg n)) := by
  intro k
  obtain ⟨r,hl,hr⟩ := (p k).weak _ (p k).f.avg_cont
  simp_rw [System.fixed (hf _) k ((p k).left _),System.fixed (hg _) k ((p k).right _)]
  simpa only [sub_self] using hl.sub hr

def Gibbs (s : System l u) (H : s.Test m) : ℝ :=
  ∫ w, ∫ z, H w z ∂copies (tilt s.base (s.L w)) (Fin m) ∂s.noise

theorem inserted (hb : 0 < B)
    (hf : ∀ n, (a n).Control (F n) B) (hg : ∀ n, (b n).Control (G n) B)
    (p : ∀ k, Comparison (a:=a) (b:=b) F G k) :
    Tendsto (fun n => Gibbs (a n) (F n) - Gibbs (b n) (G n)) atTop (𝓝 0) := by
  have h := (finite_moments hf hg p).restore
    (mul_pos hb (pow_pos (a 0).top_pos m)) (a 0).pos m
  simpa only [System.shared_restoration,Gibbs] using h

/-- A common polynomial growth bound on the *raw* test supplies the
absolute integrability required by the signed polynomial approximation. -/
theorem insertion {d : Channel} {g : d.Test}
    (hm : ∀ n, Measurable (Function.uncurry (F n)))
    (hm' : ∀ n, Measurable (Function.uncurry (G n)))
    (ra : ∀ n, System.Encoding (s:=a n) ((a n).raw (F n)) g)
    (rb : ∀ n, System.Encoding (s:=b n) ((b n).raw (G n)) g)
    (p : ∀ k, Comparison (a:=a) (b:=b) F G k) :
    Tendsto (fun n => Gibbs (a n) (F n) - Gibbs (b n) (G n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hg⟩ := g.first_bound
  exact inserted hB (fun n => System.of_raw (hm n) (ra n) hg)
    (fun n => System.of_raw (hm' n) (rb n) hg) p

def logChange (s : System l u) := ∫ w, Real.log (s.Z w) ∂s.noise

theorem log_insertion
    (p : ∀ k, Comparison (a:=a) (b:=b) (fun n => (a n).unitTest)
      (fun n => (b n).unitTest) k) :
    Tendsto (fun n => logChange (a n) - logChange (b n)) atTop (𝓝 0) := by
  have h := (finite_moments (fun n => (a n).unit_control) (fun n => (b n).unit_control) p).log
    (by simp) (a 0).pos
  simpa only [System.shared_log,logChange] using h

theorem transfer {X Y Z : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun n => X n - Y n) atTop (𝓝 0)) (he : ∀ n, Y n = Z n)
    (hz : Tendsto Z atTop (𝓝 r)) : Tendsto X atTop (𝓝 r) := by
  have hy : Tendsto Y atTop (𝓝 r) := (funext he).symm ▸ hz
  simpa using h.add hy

end Projection.Replica
#print axioms Projection.Replica.finite_moments
#print axioms Projection.Replica.inserted
#print axioms Projection.Replica.insertion
#print axioms Projection.Replica.log_insertion
