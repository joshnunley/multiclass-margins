import Pursuit.ClockRange
/-! Transport the strict scalar quantile back to its compact support
through a continuous real probe that separates support points. -/
open MeasureTheory Set Filter Function
open scoped Topology
noncomputable section
namespace Projection.Clock
open Projection.Observation
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {K : Set X} {f : X → ℝ} {ν : Measure X} [IsProbabilityMeasure ν]

structure Lift (ν : Measure X) (K : Set X) (f : X → ℝ) where
  p : ℝ → X
  inside : ∀ t, p t ∈ K
  law : MeasurePreserving p uniform ν
  right : ∀ x, ContinuousWithinAt p (Ici x) x
  mono : Monotone (f ∘ p)

theorem lift_exists (k : IsCompact K) (a : ∀ᵐ x ∂ν, x ∈ K)
    (hf : Continuous f) (sep : InjOn f K) : Nonempty (Lift ν K f) := by
  classical
  let : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.measurable.aemeasurable
  let R := f '' K
  have hc : IsCompact R := k.image hf
  obtain ⟨d,h⟩ := on_compact (μ:=ν.map f) hc
    ((ae_map_iff hf.measurable.aemeasurable hc.isClosed.measurableSet).mpr
      (a.mono fun _ ht => mem_image_of_mem f ht))
  let : CompactSpace K := isCompact_iff_compactSpace.mp k
  let e : K ≃ R := sep.bijOn_image.equiv f
  have c : Continuous e :=
    (hf.comp continuous_subtype_val).subtype_mk (fun x => mem_image_of_mem f x.property)
  let u : K ≃ₜ R := c.homeoOfEquivCompactToT2
  let g : R → X := fun x => (u.symm x).val
  have cg : Continuous g := continuous_subtype_val.comp u.continuous_symm
  let y : ℝ → R := fun t => ⟨d.pick t,h t⟩
  have my : Measurable y := d.mono.measurable.subtype_mk
  refine ⟨⟨g ∘ y,fun t => (u.symm (y t)).property,⟨cg.measurable.comp my,?_⟩,?_,?_⟩⟩
  · ext A hA
    obtain ⟨B,hB,eB⟩ := cg.measurable hA
    rw [Measure.map_apply (cg.measurable.comp my) hA,
      show (g ∘ y) ⁻¹' A = d.pick ⁻¹' B from congrArg (y ⁻¹' ·) eB.symm,
      ← Measure.map_apply d.mono.measurable hB,d.law.map_eq,Measure.map_apply hf.measurable hB]
    apply measure_congr
    filter_upwards [a] with x hx
    have p : g (u ⟨x,hx⟩) = x := by simp [g]
    apply propext
    change (u ⟨x,hx⟩) ∈ Subtype.val ⁻¹' B ↔ x ∈ A
    rw [eB]
    simp only [mem_preimage,p]
  · intro t
    apply (cg.tendsto (y t)).comp
    exact tendsto_subtype_rng.mpr (d.right t)
  · have hp : f ∘ g ∘ y = d.pick := funext fun t =>
      congrArg Subtype.val (u.apply_symm_apply (y t))
    rw [hp]
    exact d.mono

end Projection.Clock
#print axioms Projection.Clock.lift_exists
