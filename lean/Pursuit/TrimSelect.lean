import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpace
/-! Selecting a rule from one part of an independent sample and checking it
on the other part. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Projection.Law
variable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]

theorem select {μ : Measure Ω} {f : Ω → α} {g : Ω → β} (h : IndepFun f g μ) (hf : Measurable f)
    (hg : Measurable g) {B : ℕ → Set α} {C : ℕ → Set β} (hB : ∀ k, MeasurableSet (B k))
    (hC : ∀ k, MeasurableSet (C k)) {p : ℝ≥0∞} (hp : ∀ k, p ≤ μ (g ⁻¹' C k)) :
    p * μ (⋃ k, f ⁻¹' B k) ≤ μ (⋃ k, f ⁻¹' B k ∩ g ⁻¹' C k) := by
  have hD (k) : MeasurableSet (disjointed B k) := MeasurableSet.disjointed hB k
  have hdis : Pairwise (Function.onFun Disjoint fun k => f ⁻¹' disjointed B k) :=
    fun i j hij => (disjoint_disjointed B hij).preimage f
  have hu : ⋃ k, f ⁻¹' B k = ⋃ k, f ⁻¹' disjointed B k := by
    rw [← preimage_iUnion, ← preimage_iUnion, iUnion_disjointed]
  rw [hu, measure_iUnion hdis fun k => hf (hD k), ← ENNReal.tsum_mul_left]
  calc ∑' k, p * μ (f ⁻¹' disjointed B k) ≤ ∑' k, μ (f ⁻¹' disjointed B k ∩ g ⁻¹' C k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [h.measure_inter_preimage_eq_mul _ _ (hD k) (hC k), mul_comm]
        exact mul_le_mul_right (hp k) _
    _ = μ (⋃ k, f ⁻¹' disjointed B k ∩ g ⁻¹' C k) := by
        rw [measure_iUnion (fun i j hij => (hdis hij).mono inter_subset_left inter_subset_left)
          fun k => (hf (hD k)).inter (hg (hC k))]
    _ ≤ _ := measure_mono (iUnion_mono fun k =>
        inter_subset_inter_left _ (preimage_mono (disjointed_subset B k)))

end Projection.Law
#print axioms Projection.Law.select
