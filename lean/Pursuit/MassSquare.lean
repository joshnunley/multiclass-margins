import Pursuit.MassLog
import Mathlib.MeasureTheory.Function.L2Space
/-! The second moment needed for the conditional cascade fluctuation.
The distributional bounds are for the unshifted point cloud. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s : ℝ} {p : Ω → ℕ → A × ℝ}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]

theorem exp_sq (x : ℝ) (hx : 0 ≤ x) : (x/2)^2 ≤ Real.exp x := by
  have e := pow_le_pow_left₀ (half_pos (show 0 < x+1 by linarith)).le
    (show (x+1)/2 ≤ Real.exp (x/2) by linarith [Real.add_one_le_exp (x/2)]) 2
  rw [pow_two (Real.exp _),←Real.exp_add,add_halves] at e
  exact (pow_le_pow_left₀ (div_nonneg hx (by norm_num : (0:ℝ) ≤ 2)) (by linarith) 2).trans e

omit [IsProbabilityMeasure μ] in
theorem negative_square (hs : 0 < s) (h : PPP μ (intensity s κ) p) :
    Integrable (fun w => (max 0 (-Real.log (mass (logs (p w)))))^2) μ := by
  have hm : Measurable (fun w => (max 0 (-Real.log (mass (logs (p w)))))^2) :=
    (measurable_const.max (mass_meas.comp (measurable_pi_lambda _ fun i =>
      (h.meas i).snd)).log.neg).pow_const _
  have h0 : 0 ≤ᵐ[μ] (fun w => (max 0 (-Real.log (mass (logs (p w)))))^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).mp ?_
  rw [lintegral_eq_lintegral_meas_le μ h0 hm.aemeasurable]
  have hi := integrableOn_exp_mul_Ioi (show -(s/4) < 0 by linarith) 0
  have he := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr hi
  apply ne_top_of_le_ne_top he
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htp := mem_Ioi.mp ht
  refine le_trans (measure_mono ?_) ((mass_tail_raw hs h (√t) (by positivity)).trans ?_)
  · intro w hw
    exact (Real.sqrt_le_iff.mpr ⟨le_max_left _ _,hw⟩)
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,neg_mul,neg_le_neg_iff,le_div_iff₀ hs]
  have e := exp_sq (s*√t) (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt htp.le] at e
  linarith

theorem log_square (hs : 0 < s) (hs' : s < 1) (h : PPP μ (intensity s κ) p) :
    MemLp (fun w => Real.log (mass (logs (p w)))) 2 μ := by
  have ha := half_pos hs
  obtain ⟨hm,hi⟩ := fractional hs' ha (half_lt_self hs) h
  have hd := mass_meas.comp (measurable_pi_lambda _ fun i => (h.meas i).snd)
  apply (memLp_two_iff_integrable_sq hd.log.aestronglyMeasurable).mpr
  refine ((negative_square hs h).add (hi.div_const ((s/2/2)^2))).mono'
    (hd.log.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hm] with w hw
  let m := mass (logs (p w))
  change ‖Real.log m ^ 2‖ ≤ max 0 (-Real.log m) ^ 2 + m ^ (s/2) / (s/2/2)^2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  rcases le_total 0 (Real.log m) with e|e
  · apply le_add_of_nonneg_of_le (sq_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    have k := exp_sq (Real.log m*(s/2)) (mul_nonneg e ha.le)
    rw [Real.exp_mul,Real.exp_log hw] at k
    linarith
  rw [max_eq_right (neg_nonneg.mpr e),neg_sq]
  exact le_add_of_nonneg_right (div_nonneg (Real.rpow_nonneg hw.le _) (sq_nonneg _))
end Projection.Cascade
#print axioms Projection.Cascade.negative_square
#print axioms Projection.Cascade.log_square
