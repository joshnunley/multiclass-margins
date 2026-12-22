import Pursuit.BranchLaw
/-! Single-level expected log normalizer computed from the equality of
ranked log-weight laws. The input is integrability of the unshifted log
mass only. -/
open MeasureTheory Filter Set
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s : ℝ} {f : A → ℝ}
  {p y : Ω → ℕ → A × ℝ}

def mass (x : ℕ → ℝ) := ∑' i, Real.exp (x i)
def logs (x : ℕ → A × ℝ) (i : ℕ) := (x i).2
def value (x : ℕ → A × ℝ) (f : A → ℝ) :=
  (∑' i, Real.exp ((x i).2) * Real.exp (f (x i).1)) / mass (logs x)

theorem mass_meas : Measurable mass := Measurable.tsum fun i => (measurable_pi_apply i).exp

omit [MeasurableSpace A] in
theorem shift_mass {x z : ℕ → A × ℝ} {a : ℝ} (e : Equiv.Perm ℕ)
    (he : ∀ i, z i = ((x (e i)).1,(x (e i)).2 + (f (x (e i)).1 - a))) :
    (∑' i, Real.exp ((x i).2) * Real.exp (f (x i).1)) = Real.exp a * mass (logs z) := by
  unfold mass logs
  rw [← e.tsum_eq (fun i => Real.exp ((x i).2) * Real.exp (f (x i).1)),← tsum_mul_left]
  apply tsum_congr
  intro i
  rw [he,← Real.exp_add,← Real.exp_add]
  congr 1
  simp only
  ring

theorem branch_log [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    (h : FiniteStep s κ f) (hp : PPP μ (intensity s κ) p)
    (hr : Reorder μ (fun w i => shift s κ f (p w i)) y)
    (hrp : ∀ᵐ w ∂μ, p w ∈ ranked A)
    (hm : ∀ᵐ w ∂μ, 0 < mass (logs (p w)))
    (hi : Integrable (fun w => Real.log (mass (logs (p w)))) μ) :
    (∫ w, Real.log (value (p w) f) ∂μ) = up s κ f := by
  let L (z : ℕ → ℝ) := Real.log (mass z)
  have hL : Measurable L := mass_meas.log
  have hmp : Measurable (fun w => logs (p w)) :=
    measurable_pi_lambda _ fun i => (hp.meas i).snd
  have hmy : Measurable (fun w => logs (y w)) :=
    measurable_pi_lambda _ fun i => (hr.meas i).snd
  have he : μ.map (fun w => logs (y w)) = μ.map (fun w => logs (p w)) :=
    unchanged h hp hr hrp
  have hy : ∀ᵐ w ∂μ, 0 < mass (logs (y w)) := by
    have ht : MeasurableSet {z | 0 < mass z} := measurableSet_lt measurable_const mass_meas
    rw [← ae_map_iff hmy.aemeasurable ht,he,ae_map_iff hmp.aemeasurable ht]
    exact hm
  have hi' : Integrable (fun w => L (logs (y w))) μ := by
    change Integrable (L ∘ fun w => logs (y w)) μ
    rw [← integrable_map_measure hL.aestronglyMeasurable hmy.aemeasurable,he,
      integrable_map_measure hL.aestronglyMeasurable hmp.aemeasurable]
    exact hi
  have e : (∫ w, L (logs (y w)) ∂μ) = ∫ w, L (logs (p w)) ∂μ := by
    rw [← integral_map hmy.aemeasurable hL.aestronglyMeasurable,he,
      integral_map hmp.aemeasurable hL.aestronglyMeasurable]
  have ha : (fun w => Real.log (value (p w) f)) =ᵐ[μ]
      fun w => up s κ f + L (logs (y w)) - L (logs (p w)) := by
    filter_upwards [hr.perm,hm,hy] with w hw hw' hw''
    obtain ⟨u,hu⟩ := hw
    unfold value L
    rw [shift_mass (x:=p w) (z:=y w) (a:=up s κ f) u hu,
      Real.log_div (mul_pos (Real.exp_pos _) hw'').ne' hw'.ne',
      Real.log_mul (Real.exp_pos _).ne' hw''.ne',Real.log_exp]
  rw [integral_congr_ae ha]
  erw [integral_sub ((integrable_const (up s κ f)).add hi') hi]
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hi',e]
  simp [L]
end Projection.Cascade
#print axioms Projection.Cascade.shift_mass
#print axioms Projection.Cascade.branch_log
