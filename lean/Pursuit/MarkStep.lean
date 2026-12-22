import Pursuit.Tilt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! Fractional moments and tilted transitions, conditional on the parent.
The terminal integration is the case s = 1. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace Projection.Cascade
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure A} {ν : Measure B} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {s : ℝ} {f : A → ℝ} {g : B → ℝ}

def Z (s : ℝ) (μ : Measure A) (f : A → ℝ) := ∫ a, Real.exp (s * f a) ∂μ
def up (s : ℝ) (μ : Measure A) (f : A → ℝ) := Real.log (Z s μ f) / s
def delta (s : ℝ) (μ : Measure A) (f : A → ℝ) (a : A) := f a - up s μ f
def law (s : ℝ) (μ : Measure A) (f : A → ℝ) :=
  μ.withDensity fun a => ENNReal.ofReal (Real.exp (s * delta s μ f a))

structure FiniteStep (s : ℝ) (μ : Measure A) (f : A → ℝ) : Prop where
  pos : 0 < s
  meas : Measurable f
  fin : Integrable (fun a => Real.exp (s * f a)) μ

namespace FiniteStep
variable (h : FiniteStep s μ f) (k : FiniteStep s ν g)
include h
theorem Z_pos : 0 < Z s μ f := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) h.fin).mpr
  have he : Function.support (fun a => Real.exp (s * f a)) = Set.univ :=
    Set.eq_univ_of_forall fun a => (Real.exp_pos _).ne'
  rw [he,measure_univ]
  exact zero_lt_one

theorem weight (a : A) : Real.exp (s * delta s μ f a) = Real.exp (s * f a) / Z s μ f := by
  rw [delta,up,mul_sub,Real.exp_sub,mul_div_cancel₀ _ h.pos.ne',Real.exp_log h.Z_pos]

theorem density : law s μ f = Replica.tilt μ (fun a => Real.exp (s * f a)) := by
  unfold law Replica.tilt
  simp only [h.weight,Z]

theorem probability : IsProbabilityMeasure (law s μ f) := by
  rw [isProbabilityMeasure_iff,law,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simp_rw [h.weight]
  rw [← ofReal_integral_eq_lintegral_ofReal (h.fin.div_const _)
    (Eventually.of_forall fun _ => div_nonneg (Real.exp_pos _).le h.Z_pos.le),
    integral_div]
  change ENNReal.ofReal (Z s μ f / Z s μ f) = 1
  rw [div_self h.Z_pos.ne',ENNReal.ofReal_one]

include k
omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem add : FiniteStep s (μ.prod ν) (fun z => f z.1 + g z.2) := by
  refine ⟨h.pos,(h.meas.comp measurable_fst).add (k.meas.comp measurable_snd),?_⟩
  simp only [mul_add,Real.exp_add]
  exact h.fin.mul_prod k.fin

theorem additive : up s (μ.prod ν) (fun z => f z.1 + g z.2) = up s μ f + up s ν g := by
  have e : Z s (μ.prod ν) (fun z => f z.1 + g z.2) = Z s μ f * Z s ν g := by
    unfold Z
    simp only [mul_add,Real.exp_add]
    exact integral_prod_mul (fun a => Real.exp (s * f a)) (fun b => Real.exp (s * g b))
  rw [up,e,Real.log_mul h.Z_pos.ne' k.Z_pos.ne',add_div]
  rfl

theorem factor : law s (μ.prod ν) (fun z => f z.1 + g z.2) =
    (law s μ f).prod (law s ν g) := by
  have hm : Measurable (fun a => ENNReal.ofReal (Real.exp (s * delta s μ f a))) :=
    ((h.meas.sub_const _).const_mul _).exp.ennreal_ofReal
  have hn : Measurable (fun a => ENNReal.ofReal (Real.exp (s * delta s ν g a))) :=
    ((k.meas.sub_const _).const_mul _).exp.ennreal_ofReal
  unfold law
  rw [prod_withDensity hm hn]
  apply withDensity_congr_ae
  filter_upwards with z
  simp only [delta,h.additive k,add_sub_add_comm,mul_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem two (F : A → ℝ) (G : B → ℝ) :
    (∫ z, F z.1 * G z.2 ∂law s (μ.prod ν) (fun z => f z.1 + g z.2)) =
      (∫ a, F a ∂law s μ f) * ∫ b, G b ∂law s ν g := by
  have := h.probability
  have := k.probability
  rw [h.factor k,integral_prod_mul]
end FiniteStep
end Projection.Cascade
#print axioms Projection.Cascade.FiniteStep.probability
#print axioms Projection.Cascade.FiniteStep.additive
#print axioms Projection.Cascade.FiniteStep.factor
#print axioms Projection.Cascade.FiniteStep.two
