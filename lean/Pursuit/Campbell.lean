import Pursuit.Branch
/-! The intensity identity for arbitrary nonnegative functions, directly
from the finite count law. No moment formula is part of the PPP input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
namespace Projection.Cascade
variable {Ω A E : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  {μ : Measure Ω} {κ : Measure A} {ν : Measure E} {s : ℝ}
  {p : Ω → ℕ → A × ℝ} {q : Ω → ℕ → E}

theorem count_law (h : PPP μ ν q) {t : Set E} (ht : MeasurableSet t) (hf : ν t ≠ ∞) :
    μ.map (fun w => count (q w) t) =
      (poissonMeasure (ν t).toNNReal).map (Nat.cast : ℕ → ℝ≥0∞) := by
  have b := h.bins (fun _ : Unit => t) (fun _ => ht) (fun _ => hf)
    (fun _ _ he => (he rfl).elim)
  have e := congrArg (Measure.map (Function.eval (β:=fun _ : Unit => ℝ≥0∞) ())) b
  erw [Measure.map_map (measurable_pi_apply ()) (measurable_pi_lambda _ fun _ => count_meas h.meas ht),
    (measurePreserving_eval _ ()).map_eq] at e
  exact e

theorem poisson_mean (r : ℝ≥0) :
    (∫⁻ n, (n : ℝ≥0∞) ∂poissonMeasure r) = r := by
  let f (n : ℕ) := n * (Real.exp (-r) * r ^ n / (n.factorial:ℝ))
  have e : HasSum f (r:ℝ) := by
    apply (hasSum_nat_add_iff' 1).mp
    have e' := (hasSum_one_poissonMeasure r).mul_left (r:ℝ)
    simpa [f] using (show HasSum (fun n => f (n+1)) ((r:ℝ)*1) by
      refine e'.congr_fun ?_
      intro n
      unfold f
      rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
      field_simp)
  rw [lintegral_countable',←ENNReal.ofReal_coe_nnreal,← e.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold f; positivity) e.summable]
  apply tsum_congr
  intro n
  simp only [poissonMeasure_singleton,f,ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast]

theorem intensity_set (h : PPP μ ν q) {t : Set E} (ht : MeasurableSet t) (hf : ν t ≠ ∞) :
    (Measure.sum fun i => μ.map (fun w => q w i)) t = ν t := by
  have e : (∫⁻ w, count (q w) t ∂μ) = ν t := by
    have hm := count_meas h.meas ht
    change (∫⁻ w, id (count (q w) t) ∂μ) = _
    rw [←lintegral_map measurable_id hm,count_law h ht hf,
      lintegral_map measurable_id (measurable_of_countable _)]
    simp only [id_eq,poisson_mean,ENNReal.coe_toNNReal hf]
  rw [Measure.sum_apply _ ht,← e,count_lemma] 
  where
  count_lemma : (∫⁻ w, count (q w) t ∂μ) = ∑' i, μ.map (fun w => q w i) t := by
    unfold count
    rw [lintegral_tsum (f:=fun i w => t.indicator (fun _ => (1:ℝ≥0∞)) (q w i)) (fun i => ((measurable_const.indicator ht).comp (h.meas i)).aemeasurable)]
    apply tsum_congr
    intro i
    rw [←lintegral_map (measurable_const.indicator ht) (h.meas i)]
    exact lintegral_indicator_one ht

theorem intensity_measure [IsProbabilityMeasure κ] (hs : 0 < s)
    (h : PPP μ (intensity s κ) p) :
    (Measure.sum fun i => μ.map (fun w => p w i)) = intensity s κ := by
  ext t ht
  let v (n : ℕ) := t ∩ cut (univ : Set A) (-(n:ℝ))
  have hv : Monotone v := fun _ _ he _ hz =>
    ⟨hz.1,hz.2.1,mem_Ioi.mpr (lt_of_le_of_lt (neg_le_neg (Nat.cast_le.mpr he)) (mem_Ioi.mp hz.2.2))⟩
  have e : (⋃ n, v n) = t := by
    apply le_antisymm (iUnion_subset fun _ => inter_subset_left)
    intro z hz
    obtain ⟨n,hn⟩ := exists_nat_gt (-z.2)
    exact mem_iUnion.mpr ⟨n,hz,mem_univ _,neg_lt.mp hn⟩
  rw [←e,hv.measure_iUnion,hv.measure_iUnion]
  apply iSup_congr
  intro n
  exact intensity_set h (ht.inter (MeasurableSet.univ.prod measurableSet_Ioi))
    (ne_top_of_le_ne_top (finite_tail hs _) (measure_mono inter_subset_right))

theorem campbell [IsProbabilityMeasure κ] (hs : 0 < s)
    (h : PPP μ (intensity s κ) p) {f : A × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∑' i, f (p w i) ∂μ) = ∫⁻ z, f z ∂intensity s κ := by
  rw [←intensity_measure hs h,lintegral_sum_measure,
    lintegral_tsum (f:= fun i w => f (p w i)) (fun i => (hf.comp (h.meas i)).aemeasurable)]
  exact tsum_congr fun i => (lintegral_map hf (h.meas i)).symm
end Projection.Cascade
#print axioms Projection.Cascade.count_law
#print axioms Projection.Cascade.poisson_mean
#print axioms Projection.Cascade.campbell
