import Pursuit.RecursiveStep
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
/-! Bind conditional child laws to an ancestral mark. Its own fractional
tilt changes only the ancestor marginal. This is the second operation
needed to iterate Carries.lift under arbitrary conditional kernels. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  {σ : Measure X} [IsProbabilityMeasure σ]
  {κ : Kernel X A} {ν : Kernel X B} [IsMarkovKernel κ] [IsMarkovKernel ν]
  {s : ℝ} {f : X → ℝ} {T : X → A → B} {w : X × A → ℝ} {v : X × B → ℝ}

def fiber (T : X → A → B) (z : X × A) := (z.1,T z.1 z.2)

theorem map_fiber (ht : Measurable (Function.uncurry T))
    (he : ∀ᵐ x ∂σ, MeasurePreserving (T x) (κ x) (ν x)) :
    MeasurePreserving (fiber T) (σ ⊗ₘ κ) (σ ⊗ₘ ν) := by
  have hm : Measurable (fiber T) := measurable_fst.prodMk ht
  refine ⟨hm,?_⟩
  ext t h
  rw [Measure.map_apply hm h,Measure.compProd_apply (hm h),Measure.compProd_apply h]
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [←hx.map_eq,Measure.map_apply hx.measurable (measurable_prodMk_left h)]
  rfl

theorem bind_child (ht : Measurable (Function.uncurry T)) (hw : Measurable w)
    (hv : Measurable v) (hf : Measurable f)
    (hc : ∀ᵐ x ∂σ, Carries (κ x) (ν x) (T x) (fun y => w (x,y))
       (fun y => v (x,y)) (fun _ => f x)) :
    Carries (σ ⊗ₘ κ) (σ ⊗ₘ ν) (fiber T) w v (fun z => f z.1) := by
  have h := map_fiber ht (hc.mono fun _ h => h.transport)
  refine ⟨h,hw,hv,hf.comp measurable_fst,?_⟩
  exact Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun hw
    ((hf.comp measurable_fst).exp.mul (hv.comp h.measurable)))
      (hc.mono fun _ h => h.relation)

theorem finite_fiber (h : FiniteStep s σ f) (ν : Kernel X B) [IsMarkovKernel ν] :
    FiniteStep s (σ ⊗ₘ ν) (fun z => f z.1) ∧
    up s (σ ⊗ₘ ν) (fun z => f z.1) = up s σ f := by
  have hp : MeasurePreserving Prod.fst (σ ⊗ₘ ν) σ :=
    ⟨measurable_fst,Measure.fst_compProd σ ν⟩
  have hi := hp.integrable_comp_of_integrable h.fin
  refine ⟨⟨h.pos,h.meas.comp measurable_fst,hi⟩,?_⟩
  have e : (∫ z, Real.exp (s*f z.1) ∂σ ⊗ₘ ν) = ∫ x, Real.exp (s*f x) ∂σ := by
    erw [←integral_map (f:=fun x => Real.exp (s*f x)) hp.measurable.aemeasurable
      (h.meas.const_mul _).exp.aestronglyMeasurable,hp.map_eq]
  unfold up Z
  rw [e]

theorem tilt_fiber (h : FiniteStep s σ f) (ν : Kernel X B) [IsMarkovKernel ν] :
    law s (σ ⊗ₘ ν) (fun z => f z.1) = law s σ f ⊗ₘ ν := by
  have := h.probability
  ext t ht
  let g (x) := ENNReal.ofReal (Real.exp (s * delta s σ f x))
  have hm : Measurable g := ((h.meas.sub_const _).const_mul _).exp.ennreal_ofReal
  rw [Measure.compProd_apply ht]
  have e : law s (σ ⊗ₘ ν) (fun z => f z.1) = (σ ⊗ₘ ν).withDensity (fun z => g z.1) := by
    simp only [law,g,delta,(finite_fiber h ν).2]
  erw [e,withDensity_apply _ ht,←lintegral_indicator ht,
    Measure.lintegral_compProd ((hm.comp measurable_fst).indicator ht),law,
    lintegral_withDensity_eq_lintegral_mul_non_measurable σ hm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro x
  have hx : MeasurableSet ((Prod.mk x) ⁻¹' t) := measurable_prodMk_left ht
  rw [Pi.mul_apply,← lintegral_indicator_one hx,←lintegral_const_mul _ (measurable_one.indicator hx)]
  apply lintegral_congr
  intro y
  by_cases hy : (x,y) ∈ t <;> simp [hy,g]
end Projection.Cascade
#print axioms Projection.Cascade.map_fiber
#print axioms Projection.Cascade.bind_child
#print axioms Projection.Cascade.finite_fiber
#print axioms Projection.Cascade.tilt_fiber
