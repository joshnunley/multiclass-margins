import Pursuit.PoissonExist
import Pursuit.ColorCanonical
/-! The ranked Poisson process with exponential intensity, and with it every cascade source. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology NNReal
noncomputable section
namespace Projection.Cascade.Renewal
variable {A : Type} [MeasurableSpace A] {s : ℝ}

/-- The log weight of an arrival time. -/
def level (s y : ℝ) : ℝ := -Real.log (s * y) / s

theorem level_meas (s : ℝ) : Measurable (level s) := by unfold level; fun_prop

theorem level_mp (hs : 0 < s) : MeasurePreserving (level s) (volume.restrict (Ioi (0:ℝ))) (volume.withDensity (rate s)) := by
  refine ⟨level_meas s, ?_⟩
  ext B hB
  set f : ℝ → ℝ := fun x => Real.exp (-s * x) / s with hf
  have back (x : ℝ) : level s (f x) = x := by
    rw [level, hf]
    simp only
    rw [mul_div_cancel₀ _ hs.ne', Real.log_exp]
    field_simp
  have inj : InjOn f univ := fun x _ y _ h => by rw [← back x, ← back y, h]
  have im : f '' univ = Ioi (0:ℝ) := by
    ext y
    simp only [image_univ, mem_range, mem_Ioi]
    refine ⟨fun ⟨x, hx⟩ => hx ▸ div_pos (Real.exp_pos _) hs, fun hy => ⟨level s y, ?_⟩⟩
    have : -s * (-Real.log (s * y) / s) = Real.log (s * y) := by field_simp
    rw [hf]; simp only
    rw [level, this, Real.exp_log (mul_pos hs hy), mul_div_cancel_left₀ _ hs.ne']
  have der (x : ℝ) : HasDerivAt f (-Real.exp (-s * x)) x := by
    have h := ((hasDerivAt_id x).const_mul (-s)).exp.div_const s
    refine h.congr_deriv ?_
    simp only [id]; field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ (fun x _ => (der x).hasDerivWithinAt) inj
    fun y => (level s ⁻¹' B).indicator (fun _ => (1:ℝ≥0∞)) y
  rw [im, lintegral_indicator_const (level_meas s hB), one_mul] at h
  rw [Measure.map_apply (level_meas s) hB, h, withDensity_apply _ hB, Measure.restrict_univ, ← lintegral_indicator hB]
  refine lintegral_congr fun x => ?_
  rw [abs_neg, abs_of_pos (Real.exp_pos _)]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx, indicator_of_mem (by rw [mem_preimage, back]; exact hx), mul_one]; rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem (by rw [mem_preimage, back]; exact hx), mul_zero]

theorem intensity_prod (κ : Measure A) [IsProbabilityMeasure κ] : intensity s κ = κ.prod (volume.withDensity (rate s)) :=
  (prod_withDensity_right (rate_meas s)).symm

/-- The marked points in log-weight coordinates. -/
def ranks (s : ℝ) (w : ℕ → A × ℝ) : Cloud A := fun n => Prod.map id (level s) (points 0 w n)

theorem ranks_meas (s : ℝ) : Measurable (ranks s : (ℕ → A × ℝ) → Cloud A) :=
  measurable_pi_lambda _ fun n => (measurable_id.prodMap (level_meas s)).comp (points_at 0 n)

omit [MeasurableSpace A] in
theorem ranks_sorted (hs : 0 < s) {w : ℕ → A × ℝ} (hw : ∀ n, 0 < (w n).2) : ranks s w ∈ ranked A := by
  refine strictAnti_nat_of_succ_lt fun n => ?_
  have h1 : 0 < spent w (n + 1) := Finset.sum_pos (fun j _ => hw j) ⟨0, by simp⟩
  have h2 : spent w (n + 1 + 1) = spent w (n + 1) + (w (n + 1)).2 := Finset.sum_range_succ _ _
  simp only [ranks, points, Prod.map_snd, zero_add, level]
  refine div_lt_div_of_pos_right (neg_lt_neg (Real.log_lt_log (by positivity) ?_)) hs
  rw [h2]
  exact mul_lt_mul_of_pos_left (lt_add_of_pos_right _ (hw _)) hs

/-- The law of the ranked marked process. -/
def cloudLaw (s : ℝ) (κ : Measure A) [IsProbabilityMeasure κ] : Measure (Cloud A) := (trail κ).map (ranks s)

instance (κ : Measure A) [IsProbabilityMeasure κ] : IsProbabilityMeasure (cloudLaw s κ) :=
  Measure.isProbabilityMeasure_map (ranks_meas s).aemeasurable

/-- **The ranked Poisson process exists**, for every positive parameter and every law of the marks. -/
theorem process (hs : 0 < s) (κ : Measure A) [IsProbabilityMeasure κ] : Process s κ (cloudLaw s κ) := by
  have h1 : MeasurePreserving (Prod.map id (level s)) (flat κ) (intensity s κ) := by
    rw [intensity_prod]; exact (MeasurePreserving.id κ).prod (level_mp hs)
  have h2 := (arrivals κ).move h1
  refine ⟨⟨fun j => measurable_pi_apply j, fun {I} _ t ht hf hd => ?_⟩, ?_⟩
  · have hc : Measurable fun x : Cloud A => counts t (id x) :=
      measurable_pi_lambda _ fun i => count_meas (p := id) (fun j => measurable_pi_apply j) (ht i)
    rw [cloudLaw, Measure.map_map hc (ranks_meas s)]
    exact h2.bins t ht hf hd
  · have hm := ranks_meas (A := A) s
    refine (ae_map_iff hm.aemeasurable ?_).mpr ((waits_pos κ).mono fun w hw => ranks_sorted hs hw)
    exact measurable_ranked A
end Renewal

/-- Every positive parameter has a source. -/
theorem Rank.source {s : ℝ} (hs : 0 < s) : Nonempty (Rank.Source s) := ⟨⟨_, Renewal.process hs Rank.Haar⟩⟩

/-- All sources exist, so results that assume them hold without this hypothesis. -/
theorem sources : Sources := fun _ hs _ => Rank.source hs
end Projection.Cascade
#print axioms Projection.Cascade.Renewal.process
#print axioms Projection.Cascade.sources
