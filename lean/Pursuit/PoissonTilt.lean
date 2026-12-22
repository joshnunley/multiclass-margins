import Pursuit.MarkStep
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
/-! In log-weight coordinates the child intensity is exp(-s x) dx,
up to a constant. The intensity equality is for the entire marked process. -/
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {A : Type} [MeasurableSpace A] {μ : Measure A} {s : ℝ} {f : A → ℝ}
def rate (s x : ℝ) := ENNReal.ofReal (Real.exp (-s * x))
def intensity (s : ℝ) (μ : Measure A) : Measure (A × ℝ) :=
  (μ.prod volume).withDensity fun z => rate s z.2
def shift (s : ℝ) (μ : Measure A) (f : A → ℝ) (z : A × ℝ) :=
  (z.1,z.2 + delta s μ f z.1)

theorem rate_meas (s : ℝ) : Measurable (rate s) :=
  (measurable_id.const_mul _).exp.ennreal_ofReal

theorem shift_meas (s : ℝ) (μ : Measure A) (hf : Measurable f) :
    Measurable (shift s μ f) :=
  measurable_fst.prodMk (measurable_snd.add ((hf.comp measurable_fst).sub_const _))

theorem rate_translate (s a : ℝ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, rate s x * F (x+a)) =
      ENNReal.ofReal (Real.exp (s*a)) * ∫⁻ x, rate s x * F x := by
  rw [← lintegral_const_mul (f:=fun x => rate s x * F x) _ ((rate_meas s).mul hF),
    ← lintegral_add_right_eq_self
      (fun x => ENNReal.ofReal (Real.exp (s*a)) * (rate s x * F x)) a]
  apply lintegral_congr
  intro x
  rw [← mul_assoc,rate,rate,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add,
    show s * a + -s * (x+a) = -s*x by ring]

theorem intensity_eval (s : ℝ) (μ : Measure A) {F : A × ℝ → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂intensity s μ) = ∫⁻ a, ∫⁻ x, rate s x * F (a,x) ∂volume ∂μ := by
  have h : Measurable (fun z : A × ℝ => rate s z.2) := (rate_meas s).comp measurable_snd
  rw [intensity,lintegral_withDensity_eq_lintegral_mul _ h hF,
    lintegral_prod _ (h.mul hF).aemeasurable]
  rfl

theorem marking (s : ℝ) (μ : Measure A) (hf : Measurable f) :
    MeasurePreserving (shift s μ f) (intensity s μ) (intensity s (law s μ f)) := by
  have hm := shift_meas s μ hf
  refine ⟨hm,?_⟩
  ext t ht
  let F : A × ℝ → ℝ≥0∞ := t.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator ht
  have eq (ν : Measure (A × ℝ)) : ν t = ∫⁻ z, F z ∂ν := by
    simp [F,lintegral_indicator ht]
  rw [eq,eq (intensity s (law s μ f)),lintegral_map hF hm,
    intensity_eval (F:=fun z => F (shift s μ f z)) _ _ (hF.comp hm),intensity_eval _ _ hF,law]
  have hd : Measurable (fun a => ENNReal.ofReal (Real.exp (s * delta s μ f a))) :=
    ((hf.sub_const _).const_mul _).exp.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable μ hd
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply lintegral_congr
  intro a
  exact rate_translate s (delta s μ f a) (hF.comp (measurable_const.prodMk measurable_id))

end Projection.Cascade
#print axioms Projection.Cascade.rate_translate
#print axioms Projection.Cascade.marking
