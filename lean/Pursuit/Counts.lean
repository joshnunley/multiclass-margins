import Pursuit.Arrival
/-! The joint law of the counts in disjoint sets of bounded time, from the renewal equation of
their characteristic function. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal Topology NNReal
noncomputable section
namespace Projection.Cascade.Renewal
variable {A : Type} [MeasurableSpace A] {I : Type} [Fintype I]

/-- A linear statistic of the counts. -/
def score (τ : I → ℝ) (s : I → Set (A × ℝ)) (t : ℝ) (w : ℕ → A × ℝ) : ℝ :=
  ∑ i, τ i * (count (points t w) (s i)).toReal

/-- The factor contributed by one point. -/
def factor (τ : I → ℝ) (s : I → Set (A × ℝ)) (z : A × ℝ) : ℂ :=
  Complex.exp ((∑ i, τ i * ((s i).indicator (fun _ => (1:ℝ)) z) : ℝ) * Complex.I)

theorem unit_exp (x : ℝ) : ‖Complex.exp (x * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

omit [MeasurableSpace A] in
theorem factor_norm (τ : I → ℝ) (s : I → Set (A × ℝ)) (z : A × ℝ) : ‖factor τ s z‖ = 1 := unit_exp _

variable {τ : I → ℝ} {s : I → Set (A × ℝ)}

theorem factor_meas (hs : ∀ i, MeasurableSet (s i)) : Measurable (factor τ s) := by
  unfold factor
  have : Measurable fun z : A × ℝ => ∑ i, τ i * ((s i).indicator (fun _ => (1:ℝ)) z) :=
    Finset.measurable_sum _ fun i _ => (measurable_const.indicator (hs i)).const_mul _
  exact ((Complex.measurable_ofReal.comp this).mul_const _).cexp

theorem score_meas (hs : ∀ i, MeasurableSet (s i)) : Measurable fun p : ℝ × (ℕ → A × ℝ) => score τ s p.1 p.2 :=
  Finset.measurable_sum _ fun i _ => ((count_joint (hs i)).ennreal_toReal).const_mul _

theorem wave_meas (hs : ∀ i, MeasurableSet (s i)) :
    Measurable fun p : ℝ × (ℕ → A × ℝ) => Complex.exp (score τ s p.1 p.2 * Complex.I) :=
  ((Complex.measurable_ofReal.comp (score_meas hs)).mul_const _).cexp

theorem points_at (t : ℝ) (n : ℕ) : Measurable fun w : ℕ → A × ℝ => points t w n :=
  (measurable_pi_apply n).fst.prodMk ((spent_meas (n + 1)).const_add t)

theorem count_at (t : ℝ) {u : Set (A × ℝ)} (hu : MeasurableSet u) : Measurable fun w : ℕ → A × ℝ => count (points t w) u :=
  count_meas (points_at t) hu

theorem wave_meas_at (hs : ∀ i, MeasurableSet (s i)) (t : ℝ) :
    Measurable fun w : ℕ → A × ℝ => Complex.exp (score τ s t w * Complex.I) := by
  have h : Measurable fun w : ℕ → A × ℝ => score τ s t w :=
    Finset.measurable_sum _ fun i _ => ((count_at t (hs i)).ennreal_toReal).const_mul _
  exact ((Complex.measurable_ofReal.comp h).mul_const _).cexp

omit [MeasurableSpace A] in
theorem score_cons {T : ℝ} (hT : ∀ i, ∀ z ∈ s i, z.2 ≤ T) (t : ℝ) (z : A × ℝ) {w : ℕ → A × ℝ}
    (hw : Tendsto (spent w) atTop atTop) :
    Complex.exp (score τ s t (cons z w) * Complex.I) =
      factor τ s (z.1, t + z.2) * Complex.exp (score τ s (t + z.2) w * Complex.I) := by
  rw [factor, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  unfold score
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [count_cons, ENNReal.toReal_add ?_ (count_finite hw (hT i) _), mul_add]
  · congr 2
    by_cases h : (z.1, t + z.2) ∈ s i <;> simp [h]
  · by_cases h : (z.1, t + z.2) ∈ s i <;> simp [h]

variable (κ : Measure A) [IsProbabilityMeasure κ]

/-- The characteristic function with the clock started at `t`. -/
def wave (τ : I → ℝ) (s : I → Set (A × ℝ)) (t : ℝ) : ℂ := ∫ w, Complex.exp (score τ s t w * Complex.I) ∂trail κ

omit [IsProbabilityMeasure κ] in
/-- The mean factor of a point at time `y`. -/
def weight (τ : I → ℝ) (s : I → Set (A × ℝ)) (y : ℝ) : ℂ := ∫ a, factor τ s (a, y) ∂κ

theorem wave_norm (t : ℝ) : ‖wave κ τ s t‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp_rw [unit_exp]; simp

theorem weight_norm (y : ℝ) : ‖weight κ τ s y‖ ≤ 1 := by
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [factor_norm]

theorem wave_measurable (hs : ∀ i, MeasurableSet (s i)) : Measurable (wave κ τ s) :=
  ((wave_meas hs).stronglyMeasurable.integral_prod_right' (ν := trail κ)).measurable

theorem weight_measurable (hs : ∀ i, MeasurableSet (s i)) : Measurable (weight κ τ s) :=
  (((factor_meas hs).comp measurable_swap).stronglyMeasurable.integral_prod_right' (ν := κ)).measurable

theorem renew (hs : ∀ i, MeasurableSet (s i)) {T : ℝ} (hT : ∀ i, ∀ z ∈ s i, z.2 ≤ T) (t : ℝ) :
    wave κ τ s t = Complex.exp t * ∫ y in Ioi t, Complex.exp (-(y:ℂ)) * (weight κ τ s y * wave κ τ s y) := by
  have hc := cons_mp (κ.prod (expMeasure 1))
  have wm := wave_meas_at (τ := τ) hs t
  have fm : Measurable fun z : A × ℝ => factor τ s (z.1, t + z.2) :=
    (factor_meas hs).comp (measurable_fst.prodMk (measurable_snd.const_add t))
  have vm : Measurable fun z : A × ℝ => wave κ τ s (t + z.2) := (wave_measurable κ hs).comp (measurable_snd.const_add t)
  have e1 : wave κ τ s t = ∫ p, Complex.exp (score τ s t (cons p.1 p.2) * Complex.I) ∂(κ.prod (expMeasure 1)).prod (trail κ) := by
    have h := integral_map (μ := (κ.prod (expMeasure 1)).prod (trail κ)) hc.measurable.aemeasurable
      (f := fun w => Complex.exp (score τ s t w * Complex.I)) (by rw [hc.map_eq]; exact wm.aestronglyMeasurable)
    rw [hc.map_eq] at h
    exact h
  have i1 : Integrable (fun p : (A × ℝ) × (ℕ → A × ℝ) => Complex.exp (score τ s t (cons p.1 p.2) * Complex.I))
      ((κ.prod (expMeasure 1)).prod (trail κ)) :=
    Integrable.of_bound (wm.comp hc.measurable).aestronglyMeasurable 1 (Eventually.of_forall fun p => (unit_exp _).le)
  have i2 : Integrable (fun z : A × ℝ => factor τ s (z.1, t + z.2) * wave κ τ s (t + z.2)) (κ.prod (expMeasure 1)) :=
    Integrable.of_bound (fm.mul vm).aestronglyMeasurable 1 (Eventually.of_forall fun z => by
      rw [norm_mul, factor_norm, one_mul]; exact wave_norm κ _)
  have e2 : wave κ τ s t = ∫ z, factor τ s (z.1, t + z.2) * wave κ τ s (t + z.2) ∂κ.prod (expMeasure 1) := by
    rw [e1, integral_prod _ i1]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [wave, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [spent_grows κ] with w hw
    exact score_cons hT t z hw
  have e3 : wave κ τ s t = ∫ x, weight κ τ s (t + x) * wave κ τ s (t + x) ∂expMeasure 1 := by
    rw [e2, integral_prod_symm _ i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [integral_mul_const]; rfl
  have em : Measurable fun x : ℝ => Real.toNNReal (Real.exp (-x)) := by fun_prop
  rw [e3, wait_eq]
  have e4 : (fun x : ℝ => ENNReal.ofReal (Real.exp (-x))) = fun x => ((Real.toNNReal (Real.exp (-x)) : ℝ≥0) : ℝ≥0∞) := rfl
  rw [e4, integral_withDensity_eq_integral_smul em]
  have e5 := (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t)
    (fun y : ℝ => Complex.exp (-(y:ℂ)) * (weight κ τ s y * wave κ τ s y)) (Ioi t)
  rw [← e5, ← integral_const_mul]
  have e6 : (fun x => t + x) ⁻¹' Ioi t = Ioi (0:ℝ) := by ext x; simp
  rw [e6]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp]
  rw [← mul_assoc (Complex.exp t), ← Complex.exp_add]
  congr 2
  push_cast; ring

theorem wave_end {T : ℝ} (hT : ∀ i, ∀ z ∈ s i, z.2 ≤ T) : wave κ τ s T = 1 := by
  have h : ∀ᵐ w ∂trail κ, Complex.exp (score τ s T w * Complex.I) = 1 := by
    filter_upwards [waits_pos κ] with w hw
    simp [score, fun i => count_none hw (hT i)]
  rw [wave, integral_congr_ae h]; simp

omit [MeasurableSpace A] in
theorem factor_split (hd : Pairwise fun i j => Disjoint (s i) (s j)) (z : A × ℝ) :
    factor τ s z - 1 = ∑ i, (s i).indicator (fun _ => Complex.exp (τ i * Complex.I) - 1) z := by
  by_cases h : ∃ i, z ∈ s i
  · obtain ⟨i, hi⟩ := h
    have hj (j : I) (hj : j ≠ i) : z ∉ s j := fun h => disjoint_left.mp (hd hj) h hi
    rw [Finset.sum_eq_single i (fun j _ h => indicator_of_notMem (hj j h) _) (by simp), indicator_of_mem hi, factor,
      Finset.sum_eq_single i (fun j _ h => by rw [indicator_of_notMem (hj j h), mul_zero]) (by simp), indicator_of_mem hi, mul_one]
  · push Not at h
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (h i) _, factor,
      Finset.sum_eq_zero fun i _ => by rw [indicator_of_notMem (h i), mul_zero]]
    simp

/-- Marked Lebesgue measure on positive times. -/
abbrev flat (κ : Measure A) : Measure (A × ℝ) := κ.prod (volume.restrict (Ioi (0:ℝ)))

theorem wave_value (hs : ∀ i, MeasurableSet (s i)) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ i, ∀ z ∈ s i, z.2 ≤ T)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    wave κ τ s 0 = ∏ i, Complex.exp ((flat κ).real (s i) * (Complex.exp (τ i * Complex.I) - 1)) := by
  rw [solve (weight_measurable κ hs) (weight_norm κ) (wave_measurable κ hs) (wave_norm κ) (wave_end κ hT) hT0
    (renew κ hs hT), ← Complex.exp_sum]
  congr 1
  rw [intervalIntegral.integral_of_le hT0]
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (0:ℝ) T)) := ⟨by simp⟩
  have i1 : Integrable (fun z : A × ℝ => factor τ s z - 1) (κ.prod (volume.restrict (Ioc (0:ℝ) T))) :=
    Integrable.of_bound ((factor_meas hs).sub_const 1).aestronglyMeasurable 2 (Eventually.of_forall fun z => by
      refine (norm_sub_le _ _).trans ?_
      rw [factor_norm, norm_one]; norm_num)
  have e1 : ∫ y in Ioc 0 T, (weight κ τ s y - 1) = ∫ z, (factor τ s z - 1) ∂κ.prod (volume.restrict (Ioc (0:ℝ) T)) := by
    rw [integral_prod_symm _ i1]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : Integrable (fun a => factor τ s (a, y)) κ :=
      Integrable.of_bound ((factor_meas hs).comp measurable_prodMk_right).aestronglyMeasurable 1
        (Eventually.of_forall fun a => (factor_norm τ s _).le)
    simp only
    rw [integral_sub this (integrable_const _), weight]; simp
  rw [e1]
  simp_rw [factor_split hd]
  rw [integral_finsetSum _ fun i _ => (integrable_const _).indicator (hs i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator_const _ (hs i), Complex.real_smul]
  congr 2
  have e2 : κ.prod (volume.restrict (Ioc (0:ℝ) T)) = (flat κ).restrict (univ ×ˢ Iic T) := by
    rw [flat, ← Measure.prod_restrict, Measure.restrict_univ, Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have e3 : s i ⊆ univ ×ˢ Iic T := fun z hz => ⟨trivial, hT i z hz⟩
  rw [e2, measureReal_restrict_apply (hs i), inter_eq_left.mpr e3]
end Projection.Cascade.Renewal
#print axioms Projection.Cascade.Renewal.renew
#print axioms Projection.Cascade.Renewal.wave_value
