import Pursuit.PoissonEmpty
import Pursuit.FractionalMass
/-! The untilted log mass is integrable. The upper part is controlled
by a fractional moment, the lower by the Poisson void probability. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s : ℝ} {p : Ω → ℕ → A × ℝ}
  [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem negative_log (hs : 0 < s) (h : PPP μ (intensity s κ) p) :
    Integrable (fun w => max 0 (-Real.log (mass (logs (p w))))) μ := by
  have hm : Measurable (fun w => max 0 (-Real.log (mass (logs (p w))))) :=
    measurable_const.max (mass_meas.comp (measurable_pi_lambda _ fun i => (h.meas i).snd)).log.neg
  have h0 : 0 ≤ᵐ[μ] (fun w => max 0 (-Real.log (mass (logs (p w))))) :=
    Eventually.of_forall fun _ => le_max_left _ _
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable h0).mp ?_
  rw [lintegral_eq_lintegral_meas_le μ h0 hm.aemeasurable]
  have hi := integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0
  have he := (lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)).mpr hi
  apply ne_top_of_le_ne_top he
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simpa using mass_tail hs h t ht

theorem mass_log (hs : 0 < s) (hs' : s < 1) (h : PPP μ (intensity s κ) p) :
    (∀ᵐ w ∂μ, 0 < mass (logs (p w))) ∧
      Integrable (fun w => Real.log (mass (logs (p w)))) μ := by
  have ha := half_pos hs
  obtain ⟨hm,hi⟩ := fractional hs' ha (half_lt_self hs) h
  refine ⟨hm,((negative_log hs h).add (hi.div_const (s/2))).mono'
    (mass_meas.comp (measurable_pi_lambda _ fun i => (h.meas i).snd)).log.aestronglyMeasurable ?_⟩
  filter_upwards [hm] with w hw
  let m := mass (logs (p w))
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hw (s/2))
  rw [Real.log_rpow hw] at hl
  have hu : Real.log m ≤ m^(s/2) / (s/2) := (le_div_iff₀ ha).mpr (by unfold m; linarith)
  change ‖Real.log m‖ ≤ max 0 (-Real.log m) + m^(s/2) / (s/2)
  rw [Real.norm_eq_abs,abs_le]
  have hh : 0 ≤ m^(s/2) / (s/2) := div_nonneg (Real.rpow_nonneg hw.le _) ha.le
  constructor
  · linarith [le_max_right (0:ℝ) (-Real.log m)]
  · exact hu.trans (le_add_of_nonneg_left (le_max_left _ _))

theorem branch_auto [StandardBorelSpace A] [Nonempty A] {f : A → ℝ}
    (h : FiniteStep s κ f) (hs : s < 1)
    (hp : PPP μ (intensity s κ) p) (hr : ∀ᵐ w ∂μ, p w ∈ ranked A) :
    ∃ y, Reorder μ (fun w i => shift s κ f (p w i)) y ∧
      PPP μ (intensity s (law s κ f)) y ∧
      μ.map (fun w => logs (y w)) = μ.map (fun w => logs (p w)) ∧
      (∫ w, Real.log (value (p w) f) ∂μ) = up s κ f := by
  obtain ⟨hm,hi⟩ := mass_log h.pos hs hp
  exact branch h hp hr hm hi

end Projection.Cascade
#print axioms Projection.Cascade.negative_log
#print axioms Projection.Cascade.mass_log
#print axioms Projection.Cascade.branch_auto
