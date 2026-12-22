import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

/-! Determining a bounded limiting gradient entry from one-row and two-row
tests, without assuming the predicted entry depends continuously on the
observed overlap pair. -/
noncomputable section
namespace Projection.Replica
variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [NormalSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure Ω} {x : Ω → X} {p : X → ℝ}
  {e P : Ω → ℝ} {C : ℝ}

theorem orthogonal [Measure.WeaklyRegular (μ.map x)]
    (hx : Measurable x) (hi : Integrable p (μ.map x)) (he : Integrable e μ)
    (hc : 0 < C) (heb : ∀ᵐ w ∂μ, ‖e w‖ ≤ C)
    (hg : ∀ g : X →ᵇ ℝ, (∫ w, e w * g (x w) ∂μ) = 0) :
    (∫ w, e w * p (x w) ∂μ) = 0 := by
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨g,heps,hgi⟩ :=
    hi.exists_boundedContinuous_integral_sub_le (div_pos hε hc)
  have hpi := hi.comp_measurable hx
  have hgm := hgi.comp_measurable hx
  have hm := (hi.sub hgi).norm.aestronglyMeasurable
  erw [integral_map hx.aemeasurable hm] at heps
  have hip : Integrable (fun w => e w * p (x w)) μ :=
    hpi.bdd_mul he.aestronglyMeasurable heb
  have hig : Integrable (fun w => e w * g (x w)) μ :=
    hgm.bdd_mul he.aestronglyMeasurable heb
  rw [zero_add,← sub_zero (∫ w, e w * p (x w) ∂μ),← hg g,← integral_sub hip hig,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ w, C * ‖p (x w) - g (x w)‖ ∂μ := by
      refine integral_mono_ae (hip.sub hig).norm ((hpi.sub hgm).norm.const_mul _) ?_
      filter_upwards [heb] with w hw
      simp only [← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ ≤ ε := by
      rw [integral_const_mul,mul_comm]
      exact (le_div_iff₀ hc).mp heps

theorem response [Measure.WeaklyRegular (μ.map x)] (hx : Measurable x)
    (hp : Integrable p (μ.map x)) (hi : Integrable P μ) (hc : 0 < C)
    (hb : ∀ᵐ w ∂μ, ‖P w‖ ≤ C) (hpb : ∀ᵐ w ∂μ, ‖p (x w)‖ ≤ C)
    (one : ∀ g : X →ᵇ ℝ, (∫ w, P w * g (x w) ∂μ) =
      ∫ w, p (x w) * g (x w) ∂μ)
    (two : (∫ w, P w * P w ∂μ) = ∫ w, p (x w) * p (x w) ∂μ) :
    P =ᵐ[μ] p ∘ x := by
  let e := P - p ∘ x
  have hpi := hp.comp_measurable hx
  have he : Integrable e μ := hi.sub hpi
  have heb : ∀ᵐ w ∂μ, ‖e w‖ ≤ C+C := by
    filter_upwards [hb,hpb] with w hw hw'
    exact (norm_sub_le _ _).trans (add_le_add hw hw')
  have h0 := orthogonal hx hp he (add_pos hc hc) heb (by
    intro g
    have hgm := (g.continuous.measurable.comp hx).aestronglyMeasurable (μ:=μ)
    have hgb : ∀ᵐ w ∂μ, ‖g (x w)‖ ≤ ‖g‖ :=
      Eventually.of_forall (fun _ => g.norm_coe_le_norm _)
    simp only [e,Pi.sub_apply,Function.comp_apply,sub_mul]
    erw [integral_sub (hi.mul_bdd hgm hgb) (hpi.mul_bdd hgm hgb), one g, sub_self])
  have hs : Integrable (fun w => e w * e w) μ := he.mul_bdd he.aestronglyMeasurable heb
  have hz : (∫ w, e w * e w ∂μ) = 0 := by
    have hid (w) : e w * e w =
        (P w * P w - p (x w) * p (x w)) - 2 * (e w * p (x w)) := by
      simp only [e,Pi.sub_apply,Function.comp_apply]
      ring
    have h1 := hi.mul_bdd hi.aestronglyMeasurable hb
    have h2 := hpi.mul_bdd hpi.aestronglyMeasurable hpb
    have h3 := hpi.bdd_mul he.aestronglyMeasurable heb
    simp only [hid]
    erw [integral_sub (h1.sub h2) (h3.const_mul _),integral_const_mul,
      integral_sub h1 h2,h0,two]
    simp only [Function.comp_apply,sub_self,mul_zero]
  have eq := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun w => mul_self_nonneg (e w))) hs).mp hz
  filter_upwards [eq] with w hw
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hw)
end Projection.Replica
#print axioms Projection.Replica.orthogonal
#print axioms Projection.Replica.response
