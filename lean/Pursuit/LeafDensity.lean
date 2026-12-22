import Pursuit.LeafAncestry
/-! Move the conditional Gibbs law from uniform seeds to countable
paths and terminal seeds, retaining the same path permutation. -/
open MeasureTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade
open Projection.Replica
variable {X J V A : Type} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace V]
    [MeasurableSpace A] {μ : Measure X} {ν : Measure V} {ρ : Measure A}

theorem density_push {T : X → A} (h : MeasurePreserving T μ ρ) {f : A → ℝ≥0∞}
    (hf : Measurable f) : MeasurePreserving T (μ.withDensity (f ∘ T)) (ρ.withDensity f) := by
  refine ⟨h.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,withDensity_apply _ (h.measurable hs),
    withDensity_apply _ hs,←h.map_eq,setLIntegral_map hs hf h.measurable]
  rfl

theorem copy_push {T : X → A} [IsProbabilityMeasure μ]
    (h : MeasurePreserving T μ ρ) (k : ℕ) :
    MeasurePreserving (fun z i => T (z i)) (copies μ (Fin k)) (copies ρ (Fin k)) := by
  have : IsProbabilityMeasure (μ.map T) := Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  refine ⟨measurable_pi_lambda _ fun i => h.measurable.comp (measurable_pi_apply i),?_⟩
  exact (Measure.pi_map_pi (ι:=Fin k) (μ:=fun _ => μ) (f:=fun _ => T)
    (fun _ => h.measurable.aemeasurable)).trans (by rw [h.map_eq])

variable [Countable J] [MeasurableSingletonClass J] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem count_push {pick : X → J} (hm : Measurable pick) {p : J → ℝ}
    (he : ∀ i, (Measure.map pick μ).real {i} = p i) (e : Equiv.Perm J) :
    MeasurePreserving (fun x => e.symm (pick x)) μ
      (Measure.count.withDensity (fun i => ENNReal.ofReal (p (e i)))) := by
  have h : Measurable (fun x => e.symm (pick x)) := (measurable_of_countable e.symm).comp hm
  have : IsProbabilityMeasure (μ.map pick) := Measure.isProbabilityMeasure_map hm.aemeasurable
  refine ⟨h,Measure.ext_of_singleton fun i => ?_⟩
  rw [Measure.map_apply h (measurableSet_singleton i),withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton,Measure.count_singleton,mul_one,←he,ofReal_measureReal,
    Measure.map_apply hm (measurableSet_singleton _)]
  congr 1
  ext x
  exact e.symm_apply_eq

def baseCount (ν : Measure V) (p : J → ℝ) :=
  ((Measure.count : Measure J).prod ν).withDensity (fun z => ENNReal.ofReal (p z.1))

theorem count_prod_push {pick : X → J} (hm : Measurable pick) {p : J → ℝ}
    (he : ∀ i, (Measure.map pick μ).real {i} = p i) (e : Equiv.Perm J) (ν : Measure V)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun z => (e.symm (pick z.1),z.2)) (μ.prod ν)
      (baseCount ν (fun i => p (e i))) := by
  have h := (count_push hm he e).prod (MeasurePreserving.id ν)
  have a := prod_withDensity (μ:=Measure.count) (ν:=ν)
    (measurable_of_countable (fun i => ENNReal.ofReal (p (e i))))
    (measurable_const (a:=(1:ℝ≥0∞)))
  simp only [mul_one] at a
  change (Measure.count.withDensity _).prod (ν.withDensity 1) = _ at a
  rw [withDensity_one] at a
  rw [a] at h
  exact h

end Projection.Cascade
#print axioms Projection.Cascade.density_push
#print axioms Projection.Cascade.copy_push
#print axioms Projection.Cascade.count_push
#print axioms Projection.Cascade.count_prod_push
