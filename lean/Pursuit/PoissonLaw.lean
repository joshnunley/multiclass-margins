import Pursuit.PoissonTilt
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Constructions.Projective
/-! A point cloud is enumerated, with no condition on the chosen order.
A Poisson process is specified by the exact joint law of counts on
disjoint measurable sets of finite intensity. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω E E' : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace E']
  {μ : Measure Ω} {ν : Measure E} {ξ : Measure E'} {p : Ω → ℕ → E}

def count (x : ℕ → E) (t : Set E) : ℝ≥0∞ :=
  ∑' j, t.indicator (fun _ => (1:ℝ≥0∞)) (x j)

theorem count_meas (hp : ∀ j, Measurable fun w => p w j) {t : Set E} (ht : MeasurableSet t) :
    Measurable (fun w => count (p w) t) :=
  Measurable.tsum fun j => (measurable_const.indicator ht).comp (hp j)

def counts {I : Type} (t : I → Set E) (x : ℕ → E) (i : I) := count x (t i)

structure PPP (μ : Measure Ω) (ν : Measure E) (p : Ω → ℕ → E) : Prop where
  meas : ∀ j, Measurable fun w => p w j
  bins : ∀ {I : Type} [Fintype I] (t : I → Set E), (∀ i, MeasurableSet (t i)) →
    (∀ i, ν (t i) ≠ ∞) → Pairwise (fun i j => Disjoint (t i) (t j)) →
      μ.map (fun w => counts t (p w)) = Measure.pi fun i =>
        (poissonMeasure (ν (t i)).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞)

namespace PPP
theorem move (h : PPP μ ν p) {T : E → E'} (ht : MeasurePreserving T ν ξ) :
    PPP μ ξ (fun w i => T (p w i)) := by
  refine ⟨fun j => ht.measurable.comp (h.meas j),?_⟩
  intro I _ t hm hf hd
  have he (i) : ν (T ⁻¹' t i) = ξ (t i) := by
    rw [← Measure.map_apply ht.measurable (hm i),ht.map_eq]
  have hh := h.bins (fun i => T ⁻¹' t i) (fun i => ht.measurable (hm i))
    (fun i => by rw [he]; exact hf i) (fun _ _ hij => (hd hij).preimage T)
  simp only [he] at hh
  have eq (w) : counts (fun i => T ⁻¹' t i) (p w) = counts t (fun i => T (p w i)) := by
    funext i
    unfold counts count
    apply tsum_congr
    intro j
    exact Set.indicator_comp_right T (g:=fun _ => (1:ℝ≥0∞)) (s:=t i)
  simpa only [eq] using hh

theorem mark {A : Type} [MeasurableSpace A] {s : ℝ} {κ : Measure A}
    {x : Ω → ℕ → A × ℝ} {f : A → ℝ} (h : PPP μ (intensity s κ) x)
    (hf : Measurable f) :
    PPP μ (intensity s (law s κ f)) (fun w i => shift s κ f (x w i)) :=
  h.move (marking s κ hf)

theorem relabel (h : PPP μ ν p) {q : Ω → ℕ → E} (hm : ∀ j, Measurable fun w => q w j)
    (hr : ∀ᵐ w ∂μ, ∃ e : Equiv.Perm ℕ, ∀ j, q w j = p w (e j)) :
    PPP μ ν q := by
  refine ⟨hm,?_⟩
  intro I _ t ht hf hd
  rw [← h.bins t ht hf hd]
  apply Measure.map_congr
  filter_upwards [hr] with w hw
  obtain ⟨e,he⟩ := hw
  funext i
  unfold counts count
  simp only [he]
  exact e.tsum_eq (fun j => (t i).indicator (fun _ => (1:ℝ≥0∞)) (p w j))

end PPP
end Projection.Cascade
#print axioms Projection.Cascade.PPP.move
#print axioms Projection.Cascade.PPP.mark
#print axioms Projection.Cascade.PPP.relabel
