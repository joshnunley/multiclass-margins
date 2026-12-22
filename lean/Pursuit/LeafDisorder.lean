import Pursuit.LeafDraw
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
/-! Realize the marked tree conditional on its bare projection with a
single fresh seed. Different replicas see the very same realization. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B]
    {μ : Measure A} {ρ : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

structure Refresh (μ : Measure A) (ρ : Measure B) (T : A → B) where
  sample : B × I → A
  law : MeasurePreserving sample (ρ.prod volume) μ
  bare : ∀ᵐ z ∂ρ.prod volume, T (sample z) = z.1

theorem refresh_exists {T : A → B} (ht : MeasurePreserving T μ ρ) :
    Nonempty (Refresh μ ρ T) := by
  let F (a : A) := (T a,a)
  have mf : Measurable F := ht.measurable.prodMk measurable_id
  let π := μ.map F
  have : IsProbabilityMeasure π := Measure.isProbabilityMeasure_map mf.aemeasurable
  have fst : π.fst = ρ := by
    rw [Measure.fst,show π = μ.map F from rfl,Measure.map_map measurable_fst mf]
    exact ht.map_eq
  have snd : MeasurePreserving Prod.snd π μ := by
    refine ⟨measurable_snd,?_⟩
    rw [show π = μ.map F from rfl,Measure.map_map measurable_snd mf]
    exact Measure.map_id
  let K := π.condKernel
  obtain ⟨g,hg,hl⟩ := K.exists_measurable_map_eq_unitInterval
  have law : MeasurePreserving (fiber g) (ρ.prod volume) π := by
    have h : MeasurePreserving (fiber g) (ρ ⊗ₘ Kernel.const B volume) (ρ ⊗ₘ K) :=
      map_fiber hg (Eventually.of_forall fun b => ⟨hg.comp measurable_prodMk_left,hl b⟩)
    rw [Measure.compProd_const,←fst,Measure.disintegrate π K,fst] at h
    exact h
  refine ⟨⟨Function.uncurry g,snd.comp law,?_⟩⟩
  have he : ∀ᵐ z ∂π, T z.2 = z.1 := by
    exact (ae_map_iff mf.aemeasurable (measurableSet_eq_fun
      (ht.measurable.comp measurable_snd) measurable_fst)).mpr (Eventually.of_forall fun _ => rfl)
  exact law.quasiMeasurePreserving.ae he

end Projection.Cascade
#print axioms Projection.Cascade.refresh_exists
