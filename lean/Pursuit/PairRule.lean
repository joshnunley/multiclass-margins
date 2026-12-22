import Pursuit.Tangent
/-! The k=2 Ghirlanda--Guerra identity on measurable rectangles. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Clock
variable {Ω X E : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {μ : Measure Ω} {ν : Measure X} {s u : Ω → X}

/-- Both edges share a vertex and have one-edge law ν. -/
structure PairRule (μ : Measure Ω) (ν : Measure X) (s u : Ω → X) : Prop where
  first : Measurable s
  next : Measurable u
  rect : ∀ A B, MeasurableSet A → MeasurableSet B →
    2 * μ {w | s w ∈ A ∧ u w ∈ B} = ν A * ν B + ν (A ∩ B)

namespace PairRule
variable (h : PairRule μ ν s u) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
include h

theorem pair_law :
    μ.map (fun w => (s w,u w)) + μ.map (fun w => (s w,u w)) =
      ν.prod ν + ν.map (fun x => (x,x)) := by
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.add_apply,Measure.add_apply,Measure.prod_prod,← two_mul,
    Measure.map_apply (h.first.prodMk h.next) (hA.prod hB),
    Measure.map_apply (show Measurable (fun x : X => (x,x)) from measurable_id.prodMk measurable_id) (hA.prod hB)]
  exact h.rect A B hA hB

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem average {f : X × X → E} (hf : StronglyMeasurable f)
    (hi : Integrable f (ν.prod ν)) (hd : Integrable (fun x => f (x,x)) ν) :
    Integrable (fun w => f (s w,u w)) μ ∧
    (2:ℝ) • (∫ w, f (s w,u w) ∂μ) =
      (∫ w, f w ∂ν.prod ν) + ∫ x, f (x,x) ∂ν := by
  have hm : Measurable (fun x : X => (x,x)) := measurable_id.prodMk measurable_id
  have hp : Measurable (fun w => (s w,u w)) := h.first.prodMk h.next
  have hd' := (integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable).mpr hd
  have ha := hi.add_measure hd'
  rw [← h.pair_law,integrable_add_measure] at ha
  refine ⟨(integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp ha.1,?_⟩
  rw [two_smul,← integral_map hp.aemeasurable hf.aestronglyMeasurable,
    ← integral_add_measure ha.1 ha.1,h.pair_law,integral_add_measure hi hd',
    integral_map hm.aemeasurable hf.aestronglyMeasurable]

theorem independent_ae {p : X × X → Prop} (hp : MeasurableSet {x | p x})
    (hx : ∀ᵐ w ∂μ, p (s w,u w)) : ∀ᵐ x ∂ν.prod ν, p x := by
  have e : ∀ᵐ x ∂μ.map (fun w => (s w,u w)), p x :=
    (ae_map_iff (h.first.prodMk h.next).aemeasurable hp).mpr hx
  have t := (ae_add_measure_iff.mpr (And.intro e e))
  rw [h.pair_law] at t
  exact (ae_add_measure_iff.mp t).1

end PairRule
end Projection.Clock
#print axioms Projection.Clock.PairRule.pair_law
#print axioms Projection.Clock.PairRule.average
#print axioms Projection.Clock.PairRule.independent_ae
