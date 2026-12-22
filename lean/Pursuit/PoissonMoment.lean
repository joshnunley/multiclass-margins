import Pursuit.Campbell
/-! A Campbell bound on the small atoms and fractional powers of the
large atoms. Only the strict range 0 < a < s < 1 is needed. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s a : ℝ} {p : Ω → ℕ → A × ℝ}

def control (a x : ℝ) := if x ≤ 0 then Real.exp x else Real.exp (a*x)
theorem control_pos (a x) : 0 ≤ control a x := by unfold control; split <;> positivity

theorem control_meas (a : ℝ) : Measurable (control a) :=
  measurable_id.exp.piecewise measurableSet_Iic (measurable_id.const_mul _).exp

theorem control_int (hs : s < 1) (ha : a < s) :
    Integrable (fun x => Real.exp (-s * x) * control a x) := by
  have h₁ := integrableOn_exp_mul_Iic (sub_pos.mpr hs) 0
  have h₂ := integrableOn_exp_mul_Ioi (sub_neg.mpr ha) 0
  rw [←integrableOn_univ,←(Iic_union_Ioi : Iic (0:ℝ) ∪ Ioi 0 = univ)]
  apply IntegrableOn.union
  · refine h₁.congr_fun (fun x hx => ?_) measurableSet_Iic
    dsimp only
    rw [control,if_pos (mem_Iic.mp hx),←Real.exp_add,show (1-s)*x = -s*x+x by ring]
  · refine h₂.congr_fun (fun x hx => ?_) measurableSet_Ioi
    dsimp only
    rw [control,if_neg (mem_Ioi.mp hx).not_ge,←Real.exp_add,show (a-s)*x = -s*x+a*x by ring]

theorem total_control [IsProbabilityMeasure κ] (hs : 0 < s) (hs' : s < 1) (ha : a < s)
    (h : PPP μ (intensity s κ) p) :
    (∀ᵐ w ∂μ, Summable fun i => control a (p w i).2) ∧
      Integrable (fun w => ∑' i, control a (p w i).2) μ := by
  let f (z : A × ℝ) := ENNReal.ofReal (control a z.2)
  have hm : Measurable f := ((control_meas a).comp measurable_snd).ennreal_ofReal
  have hne : (∫⁻ w, ∑' i, f (p w i) ∂μ) ≠ ∞ := by
    rw [campbell hs h hm,intensity_eval _ _ hm]
    simp only [rate,f,← ENNReal.ofReal_mul (Real.exp_pos _).le,lintegral_const,
      measure_univ,mul_one]
    exact (lintegral_ofReal_ne_top_iff_integrable
      (control_int hs' ha).aestronglyMeasurable
      (Eventually.of_forall fun _ => mul_nonneg (Real.exp_pos _).le (control_pos _ _))).mpr
        (control_int hs' ha)
  have hh := ae_lt_top (Measurable.tsum fun i => hm.comp (h.meas i)) hne
  have he : ∀ᵐ w ∂μ, Summable fun i => control a (p w i).2 := by
    filter_upwards [hh] with w hw
    simpa only [f,Function.comp_apply,ENNReal.toReal_ofReal (control_pos _ _)] using
      ENNReal.summable_toReal hw.ne
  refine ⟨he,(lintegral_ofReal_ne_top_iff_integrable
    (Measurable.tsum fun i => (control_meas a).comp (h.meas i).snd).aestronglyMeasurable
    (Eventually.of_forall fun _ => tsum_nonneg fun _ => control_pos _ _)).mp ?_⟩
  refine ne_of_eq_of_ne (lintegral_congr_ae ?_) hne
  filter_upwards [he] with w hw
  exact ENNReal.ofReal_tsum_of_nonneg (fun _ => control_pos _ _) hw
end Projection.Cascade
#print axioms Projection.Cascade.control_int
#print axioms Projection.Cascade.total_control
