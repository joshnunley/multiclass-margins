import Pursuit.Counts
import Pursuit.RankProduct
/-! Existence of the ranked marked Poisson process, for every mark law and branching parameter. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal Topology NNReal
noncomputable section
namespace Projection.Cascade.Renewal
variable {A : Type} [MeasurableSpace A] {I : Type} [Fintype I] (κ : Measure A) [IsProbabilityMeasure κ]
  {s : I → Set (A × ℝ)}

/-- The counts as real numbers. -/
def tally (s : I → Set (A × ℝ)) (w : ℕ → A × ℝ) (i : I) : ℝ := (count (points 0 w) (s i)).toReal

omit [Fintype I] in
theorem tally_meas (hs : ∀ i, MeasurableSet (s i)) : Measurable (tally s) :=
  measurable_pi_lambda _ fun i => (count_at 0 (hs i)).ennreal_toReal

/-- A Poisson law on the real line. -/
abbrev pois (m : ℝ≥0) : Measure ℝ := (poissonMeasure m).map (Nat.cast : ℕ → ℝ)

instance (m : ℝ≥0) : IsProbabilityMeasure (pois m) := Measure.isProbabilityMeasure_map (by fun_prop)

theorem char_eq (hs : ∀ i, MeasurableSet (s i)) (τ : EuclideanSpace ℝ I) :
    charFun (((trail κ).map (tally s)).map (toLp 2)) τ = wave κ τ s 0 := by
  have h2 : Measurable (toLp 2 : (I → ℝ) → EuclideanSpace ℝ I) := (MeasurableEquiv.toLp 2 (I → ℝ)).measurable
  rw [Measure.map_map h2 (tally_meas hs), charFun_apply, integral_map (h2.comp (tally_meas hs)).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Function.comp, PiLp.inner_apply, score, tally]
  rfl

theorem tally_law (hs : ∀ i, MeasurableSet (s i)) {T : ℝ} (hT0 : 0 ≤ T) (hT : ∀ i, ∀ z ∈ s i, z.2 ≤ T)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    (trail κ).map (tally s) = Measure.pi fun i => pois ((flat κ) (s i)).toNNReal := by
  have := Measure.isProbabilityMeasure_map (μ := trail κ) (tally_meas hs).aemeasurable
  refine charFun_eq_pi_iff.mp fun τ => ?_
  rw [char_eq κ hs, wave_value κ hs hT0 hT hd]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_map_cast_poissonMeasure]; rfl

/-- The part of a set in bounded time. -/
def early (N : ℕ) (t : Set (A × ℝ)) : Set (A × ℝ) := t ∩ univ ×ˢ Iic (N:ℝ)

theorem early_meas (N : ℕ) {t : Set (A × ℝ)} (ht : MeasurableSet t) : MeasurableSet (early N t) :=
  ht.inter (MeasurableSet.univ.prod measurableSet_Iic)

omit [MeasurableSpace A] in
theorem early_mono (t : Set (A × ℝ)) : Monotone fun N => early N t := fun _ _ h _ hz =>
  ⟨hz.1, trivial, (mem_Iic.mp hz.2.2).trans (Nat.cast_le.mpr h)⟩

omit [MeasurableSpace A] in
theorem early_union (t : Set (A × ℝ)) : ⋃ N, early N t = t := by
  ext z
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨N, hN⟩ := mem_iUnion.mp h; exact hN.1
  · obtain ⟨N, hN⟩ := exists_nat_ge z.2
    exact mem_iUnion.mpr ⟨N, h, trivial, hN⟩

theorem count_measure (x : ℕ → A × ℝ) {t : Set (A × ℝ)} (ht : MeasurableSet t) :
    (Measure.sum fun n => Measure.dirac (x n)) t = count x t := by
  rw [Measure.sum_apply _ ht]
  refine tsum_congr fun n => ?_
  rw [Measure.dirac_apply' _ ht]; rfl

theorem count_limit (x : ℕ → A × ℝ) {t : Set (A × ℝ)} (ht : MeasurableSet t) :
    Tendsto (fun N => count x (early N t)) atTop (𝓝 (count x t)) := by
  have h := tendsto_measure_iUnion_atTop (μ := Measure.sum fun n => Measure.dirac (x n)) (early_mono t)
  rw [early_union, count_measure x ht] at h
  exact h.congr fun N => count_measure x (early_meas N ht)

theorem count_mean {t : Set (A × ℝ)} (ht : MeasurableSet t) (hf : (flat κ) t ≠ ∞) :
    ∫⁻ w, count (points 0 w) t ∂trail κ = (flat κ) t := by
  have h1 (N : ℕ) : ∫⁻ w, count (points 0 w) (early N t) ∂trail κ = (flat κ) (early N t) := by
    have hfN : (flat κ) (early N t) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt hf.lt_top).ne
    have l := tally_law κ (s := fun _ : Unit => early N t) (fun _ => early_meas N ht) (Nat.cast_nonneg N) (fun _ z hz => hz.2.2)
      (fun _ _ h => (h rfl).elim)
    have l' := congrArg (Measure.map (Function.eval ())) l
    rw [Measure.map_map (measurable_pi_apply _) (tally_meas fun _ => early_meas N ht), (measurePreserving_eval _ ()).map_eq] at l'
    have e : ∀ᵐ w ∂trail κ, count (points 0 w) (early N t) = ENNReal.ofReal ((Function.eval () ∘ tally fun _ : Unit => early N t) w) := by
      filter_upwards [spent_grows κ] with w hw
      exact (ENNReal.ofReal_toReal (count_finite hw (fun z hz => hz.2.2) 0)).symm
    rw [lintegral_congr_ae e, ← lintegral_map ENNReal.measurable_ofReal ((measurable_pi_apply _).comp (tally_meas fun _ => early_meas N ht)), l',
      lintegral_map ENNReal.measurable_ofReal (by fun_prop)]
    simp only [ENNReal.ofReal_natCast]
    rw [poisson_mean, ENNReal.coe_toNNReal hfN]
  have h2 : Tendsto (fun N => ∫⁻ w, count (points 0 w) (early N t) ∂trail κ) atTop (𝓝 (∫⁻ w, count (points 0 w) t ∂trail κ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun N => (count_at 0 (early_meas N ht)).aemeasurable) ?_
      (Eventually.of_forall fun w => count_limit _ ht)
    refine Eventually.of_forall fun w N M h => ?_
    simp only
    rw [← count_measure _ (early_meas N ht), ← count_measure _ (early_meas M ht)]
    exact measure_mono (early_mono t h)
  have h3 := tendsto_measure_iUnion_atTop (μ := flat κ) (early_mono t)
  rw [early_union] at h3
  exact tendsto_nhds_unique h2 (h3.congr fun N => (h1 N).symm)

theorem count_ae {t : Set (A × ℝ)} (ht : MeasurableSet t) (hf : (flat κ) t ≠ ∞) :
    ∀ᵐ w ∂trail κ, count (points 0 w) t ≠ ∞ := by
  filter_upwards [ae_lt_top (count_at 0 ht) (by rw [count_mean κ ht hf]; exact hf)] with w hw using hw.ne

/-- The same law for all disjoint sets of finite measure. -/
theorem tally_law_all (hs : ∀ i, MeasurableSet (s i)) (hf : ∀ i, (flat κ) (s i) ≠ ∞)
    (hd : Pairwise fun i j => Disjoint (s i) (s j)) :
    (trail κ).map (tally s) = Measure.pi fun i => pois ((flat κ) (s i)).toNNReal := by
  have := Measure.isProbabilityMeasure_map (μ := trail κ) (tally_meas hs).aemeasurable
  refine charFun_eq_pi_iff.mp fun τ => ?_
  rw [char_eq κ hs]
  have hN (N : ℕ) : wave κ τ (fun i => early N (s i)) 0 =
      ∏ i, Complex.exp ((flat κ).real (early N (s i)) * (Complex.exp (τ i * Complex.I) - 1)) :=
    wave_value κ (fun i => early_meas N (hs i)) (Nat.cast_nonneg N) (fun i z hz => hz.2.2)
      fun i j h => (hd h).mono inter_subset_left inter_subset_left
  have t1 : Tendsto (fun N => wave κ τ (fun i => early N (s i)) 0) atTop (𝓝 (wave κ τ s 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun N => (wave_meas_at (fun i => early_meas N (hs i)) 0).aestronglyMeasurable) (integrable_const _)
      (fun N => Eventually.of_forall fun w => (unit_exp _).le) ?_
    filter_upwards [ae_all_iff.mpr fun i => count_ae κ (hs i) (hf i)] with w hw
    have h1 : Tendsto (fun N => score τ (fun i => early N (s i)) 0 w) atTop (𝓝 (score τ s 0 w)) :=
      tendsto_finsetSum _ fun i _ => ((ENNReal.tendsto_toReal (hw i)).comp (count_limit _ (hs i))).const_mul _
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp h1
  have t2 : Tendsto (fun N => ∏ i, Complex.exp ((flat κ).real (early N (s i)) * (Complex.exp (τ i * Complex.I) - 1))) atTop
      (𝓝 (∏ i, Complex.exp ((flat κ).real (s i) * (Complex.exp (τ i * Complex.I) - 1)))) := by
    refine tendsto_finsetProd _ fun i _ => ?_
    have h3 := tendsto_measure_iUnion_atTop (μ := flat κ) (early_mono (s i))
    rw [early_union] at h3
    have h4 := (ENNReal.tendsto_toReal (hf i)).comp h3
    exact ((Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).tendsto _).comp h4
  rw [tendsto_nhds_unique t1 (t2.congr fun N => (hN N).symm)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [charFun_map_cast_poissonMeasure]; rfl

/-- The arrival times form a Poisson process. -/
theorem arrivals : PPP (trail κ) (flat κ) (points 0) := by
  refine ⟨points_at 0, fun {I} _ t ht hf hd => ?_⟩
  have e : (fun w => counts t (points 0 w)) =ᵐ[trail κ] fun w i => ENNReal.ofReal (tally t w i) := by
    filter_upwards [ae_all_iff.mpr fun i => count_ae κ (ht i) (hf i)] with w hw
    funext i
    exact (ENNReal.ofReal_toReal (hw i)).symm
  have hm : Measurable fun (x : I → ℝ) (i : I) => ENNReal.ofReal (x i) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i).ennreal_ofReal
  rw [Measure.map_congr e]
  change (trail κ).map ((fun (x : I → ℝ) (i : I) => ENNReal.ofReal (x i)) ∘ tally t) = _
  rw [← Measure.map_map hm (tally_meas ht), tally_law_all κ ht hf hd]
  have hp (i : I) : IsProbabilityMeasure ((pois ((flat κ) (t i)).toNNReal).map ENNReal.ofReal) :=
    Measure.isProbabilityMeasure_map ENNReal.measurable_ofReal.aemeasurable
  rw [Measure.pi_map_pi fun i => ENNReal.measurable_ofReal.aemeasurable]
  congr 1
  funext i
  rw [Measure.map_map ENNReal.measurable_ofReal (by fun_prop)]
  congr 1
  funext n
  exact ENNReal.ofReal_natCast n
end Projection.Cascade.Renewal
#print axioms Projection.Cascade.Renewal.arrivals
