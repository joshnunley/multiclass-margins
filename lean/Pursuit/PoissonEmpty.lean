import Pursuit.Campbell
import Mathlib.MeasureTheory.Integral.Layercake
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s : ℝ} {p : Ω → ℕ → A × ℝ}

theorem tail_intensity [IsProbabilityMeasure κ] (hs : 0 < s) (t : ℝ) :
    intensity s κ (cut univ (-t)) = ENNReal.ofReal (Real.exp (s*t)/s) := by
  have hm : MeasurableSet (cut (univ : Set A) (-t)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  rw [intensity,withDensity_apply _ hm,cut,← Measure.prod_restrict]
  unfold rate
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) (-t)
  have h := hi.integrable.comp_snd (κ.restrict univ)
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  erw [Measure.restrict_univ,integral_fun_snd (fun x : ℝ => Real.exp (-s*x)),probReal_univ,one_smul,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hs),neg_mul_neg,neg_div_neg_eq]

theorem void [IsProbabilityMeasure κ] (hs : 0 < s) (h : PPP μ (intensity s κ) p)
    (t : ℝ) : μ {w | count (p w) (cut univ (-t)) = 0} = ENNReal.ofReal (Real.exp (-(Real.exp (s*t)/s))) := by
  have hm : MeasurableSet (cut (univ : Set A) (-t)) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  let v := intensity s κ (cut univ (-t))
  have e : (v.toNNReal:ℝ) = Real.exp (s*t)/s := by
    rw [ENNReal.coe_toNNReal_eq_toReal,show v = _ from tail_intensity (κ:=κ) hs t,
      ENNReal.toReal_ofReal (by positivity)]
  change μ ((fun w => count (p w) (cut univ (-t))) ⁻¹' {0}) = _
  rw [← Measure.map_apply (count_meas h.meas hm) (measurableSet_singleton _),
    count_law h hm (finite_tail hs _),Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
  have hn : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by ext; simp
  rw [hn,poissonMeasure_singleton,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one,e]

theorem mass_tail_raw [IsProbabilityMeasure κ] (hs : 0 < s) (h : PPP μ (intensity s κ) p)
    (t : ℝ) (ht : 0 < t) :
    μ {w | t ≤ max 0 (-Real.log (mass (logs (p w))))} ≤ ENNReal.ofReal (Real.exp (-(Real.exp (s*t)/s))) := by
  refine le_trans (measure_mono ?_) ((void hs h t).le)
  intro w hw
  have hy : Real.log (mass (logs (p w))) ≤ -t :=
    by
      have hk : t ≤ -Real.log (mass (logs (p w))) := (le_max_iff.mp hw).resolve_left ht.not_ge
      linarith
  have sm : Summable (fun i => Real.exp ((p w i).2)) := by
    by_contra hn
    change Real.log (∑' i, Real.exp ((p w i).2)) ≤ -t at hy
    rw [tsum_eq_zero_of_not_summable hn,Real.log_zero] at hy
    linarith
  change count _ _ = 0
  apply ENNReal.tsum_eq_zero.mpr
  intro i
  apply indicator_of_notMem
  intro he
  have e := sm.le_tsum i (fun _ _ => (Real.exp_pos _).le)
  have hi := Real.log_le_log (Real.exp_pos _) e
  rw [Real.log_exp] at hi
  exact (mem_Ioi.mp he.2).not_ge (hi.trans hy)

theorem mass_tail [IsProbabilityMeasure κ] (hs : 0 < s) (h : PPP μ (intensity s κ) p)
    (t : ℝ) (ht : 0 < t) :
    μ {w | t ≤ max 0 (-Real.log (mass (logs (p w))))} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  refine (mass_tail_raw hs h t ht).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [Real.exp_le_exp,neg_le_neg_iff,le_div_iff₀ hs]
  linarith [Real.add_one_le_exp (s*t)]

end Projection.Cascade
#print axioms Projection.Cascade.tail_intensity
#print axioms Projection.Cascade.void
#print axioms Projection.Cascade.mass_tail
#print axioms Projection.Cascade.mass_tail_raw
