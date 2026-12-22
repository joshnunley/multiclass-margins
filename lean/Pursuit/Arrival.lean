import Pursuit.Renewal
import Pursuit.Campbell
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Marked points at the partial sums of independent exponential waiting times. The counts in
disjoint sets of bounded time are independent Poisson variables. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal Topology NNReal
noncomputable section
namespace Projection.Cascade.Renewal
variable {A : Type} [MeasurableSpace A]

instance waitProb : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

theorem wait_eq : expMeasure 1 = (volume.restrict (Ioi (0:ℝ))).withDensity fun x => ENNReal.ofReal (Real.exp (-x)) := by
  have h : exponentialPDF 1 = (Ici (0:ℝ)).indicator fun x => ENNReal.ofReal (Real.exp (-x)) := by
    funext x
    by_cases hx : 0 ≤ x
    · rw [exponentialPDF_of_nonneg hx, indicator_of_mem (mem_Ici.mpr hx)]; simp
    · rw [exponentialPDF_of_neg (not_le.mp hx), indicator_of_notMem (by simpa using hx)]
  change volume.withDensity (exponentialPDF 1) = _
  rw [h, withDensity_indicator measurableSet_Ici, Measure.restrict_congr_set Ioi_ae_eq_Ici]

theorem wait_pos : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  rw [wait_eq]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem wait_half : ∫⁻ x, ENNReal.ofReal (Real.exp (-x)) ∂expMeasure 1 = ENNReal.ofReal (1 / 2) := by
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x)) := by fun_prop
  rw [wait_eq, lintegral_withDensity_eq_lintegral_mul _ hm hm]
  have e (x : ℝ) : ((fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) * fun x => ENNReal.ofReal (Real.exp (-x))) x =
      ENNReal.ofReal (Real.exp (-2 * x)) := by
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0)
    (Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

/-- Independent pairs of a mark and a waiting time. -/
abbrev trail (κ : Measure A) [IsProbabilityMeasure κ] : Measure (ℕ → A × ℝ) :=
  Measure.infinitePi fun _ : ℕ => κ.prod (expMeasure 1)

/-- Elapsed waiting time. -/
def spent (w : ℕ → A × ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range n, (w j).2

/-- The marked points, with the clock started at `t`. -/
def points (t : ℝ) (w : ℕ → A × ℝ) (n : ℕ) : A × ℝ := ((w n).1, t + spent w (n + 1))

theorem spent_meas (n : ℕ) : Measurable fun w : ℕ → A × ℝ => spent w n :=
  Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).snd

omit [MeasurableSpace A] in
theorem spent_cons (z : A × ℝ) (w : ℕ → A × ℝ) (n : ℕ) : spent (cons z w) (n + 1) = z.2 + spent w n := by
  rw [spent, Finset.sum_range_succ', add_comm]; rfl

theorem points_meas (n : ℕ) : Measurable fun p : ℝ × (ℕ → A × ℝ) => points p.1 p.2 n :=
  ((measurable_pi_apply n).comp measurable_snd).fst.prodMk (measurable_fst.add ((spent_meas _).comp measurable_snd))

theorem count_joint {s : Set (A × ℝ)} (hs : MeasurableSet s) :
    Measurable fun p : ℝ × (ℕ → A × ℝ) => count (points p.1 p.2) s := count_meas points_meas hs

omit [MeasurableSpace A] in
theorem count_cons (t : ℝ) (z : A × ℝ) (w : ℕ → A × ℝ) (s : Set (A × ℝ)) :
    count (points t (cons z w)) s = s.indicator (fun _ => 1) (z.1, t + z.2) + count (points (t + z.2) w) s := by
  unfold count
  rw [tsum_eq_zero_add' ENNReal.summable]
  have e0 : points t (cons z w) 0 = (z.1, t + z.2) := by
    rw [points, spent_cons]; simp [spent, cons]
  have e1 (n : ℕ) : points t (cons z w) (n + 1) = points (t + z.2) w n := by
    rw [points, points, spent_cons, add_assoc]; rfl
  simp only [e0, e1]

variable (κ : Measure A) [IsProbabilityMeasure κ]

theorem waits_pos : ∀ᵐ w ∂trail κ, ∀ n, 0 < (w n).2 := by
  rw [ae_all_iff]
  intro n
  have h1 : ∀ᵐ z ∂κ.prod (expMeasure 1), 0 < z.2 :=
    (measurePreserving_snd (μ := κ) (ν := expMeasure 1)).quasiMeasurePreserving.ae wait_pos
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => κ.prod (expMeasure 1)) n).quasiMeasurePreserving.ae h1

theorem spent_mean (n : ℕ) : ∫⁻ w, ENNReal.ofReal (Real.exp (-spent w n)) ∂trail κ = ENNReal.ofReal (1 / 2) ^ n := by
  have hm (n : ℕ) : Measurable fun w : ℕ → A × ℝ => ENNReal.ofReal (Real.exp (-spent w n)) :=
    ((spent_meas n).neg.exp).ennreal_ofReal
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    rw [← (cons_mp (κ.prod (expMeasure 1))).lintegral_comp (hm (n + 1))]
    have e (p : (A × ℝ) × (ℕ → A × ℝ)) : ENNReal.ofReal (Real.exp (-spent (cons p.1 p.2) (n + 1))) =
        ENNReal.ofReal (Real.exp (-p.1.2)) * ENNReal.ofReal (Real.exp (-spent p.2 n)) := by
      rw [spent_cons, neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp_rw [e]
    have h2 : Measurable fun x : ℝ => ENNReal.ofReal (Real.exp (-x)) := by fun_prop
    have h3 : Measurable fun z : A × ℝ => ENNReal.ofReal (Real.exp (-z.2)) := h2.comp measurable_snd
    rw [lintegral_prod_mul h3.aemeasurable (hm n).aemeasurable, ih, pow_succ, mul_comm]
    congr 1
    rw [← wait_half]
    exact (measurePreserving_snd (μ := κ) (ν := expMeasure 1)).lintegral_comp h2

/-- The waiting times add up to infinity. -/
theorem spent_grows : ∀ᵐ w ∂trail κ, Tendsto (spent w) atTop atTop := by
  have hm (n : ℕ) : Measurable fun w : ℕ → A × ℝ => ENNReal.ofReal (Real.exp (-spent w n)) :=
    ((spent_meas n).neg.exp).ennreal_ofReal
  have h1 : ∫⁻ w, ∑' n, ENNReal.ofReal (Real.exp (-spent w n)) ∂trail κ ≠ ∞ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    simp_rw [spent_mean]
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.mpr (tsub_pos_of_lt ?_).ne'
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num)
  filter_upwards [ae_lt_top (Measurable.tsum hm) h1] with w hw
  have h2 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne
  have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
  have h4 : Tendsto (fun n => Real.exp (-spent w n)) atTop (𝓝 0) := by
    refine h3.congr fun n => ?_
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  exact tendsto_neg_atBot_iff.mp (Real.tendsto_exp_comp_nhds_zero.mp h4)

variable {κ}

omit [MeasurableSpace A] in
/-- Finitely many points in bounded time. -/
theorem count_finite {w : ℕ → A × ℝ} (hw : Tendsto (spent w) atTop atTop) {T : ℝ} {s : Set (A × ℝ)}
    (hs : ∀ z ∈ s, z.2 ≤ T) (t : ℝ) : count (points t w) s ≠ ∞ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw.eventually_gt_atTop (T - t))
  unfold count
  rw [tsum_eq_sum (s := Finset.range N) fun n hn => ?_]
  · refine ENNReal.sum_ne_top.mpr fun n _ => ?_
    by_cases h : points t w n ∈ s <;> simp [h]
  · refine indicator_of_notMem (fun h => ?_) _
    have h1 := hs _ h
    have h2 := hN (n + 1) ((not_lt.mp (by simpa using hn)).trans n.le_succ)
    simp only [points] at h1
    linarith

omit [MeasurableSpace A] in
theorem count_none {w : ℕ → A × ℝ} (hw : ∀ n, 0 < (w n).2) {T : ℝ} {s : Set (A × ℝ)}
    (hs : ∀ z ∈ s, z.2 ≤ T) : count (points T w) s = 0 := by
  unfold count
  refine ENNReal.tsum_eq_zero.mpr fun n => indicator_of_notMem (fun h => ?_) _
  have h1 := hs _ h
  have h2 : 0 < spent w (n + 1) := Finset.sum_pos (fun j _ => hw j) ⟨0, by simp⟩
  simp only [points] at h1
  linarith
end Projection.Cascade.Renewal
#print axioms Projection.Cascade.Renewal.spent_grows
#print axioms Projection.Cascade.Renewal.count_finite
