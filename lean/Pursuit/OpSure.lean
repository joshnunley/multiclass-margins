import Pursuit.Avg
/-! The operator bound holds almost surely from some size on, however the
matrices of different sizes are coupled. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology
noncomputable section
namespace Projection.Law

theorem op_measure {n d : ℕ} {K : ℝ} (hK : 0 ≤ K) (hd : (d:ℝ) ≤ K * n) :
    gaussMatrix n d {X | ¬ Op (opConst K) X} ≤ ENNReal.ofReal (Real.exp (-n)) := by
  let Φ : (Fin n → Fin d → ℝ) ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have hΦ : (gaussMatrix n d).map Φ = rows (Fin n) (EuclideanSpace ℝ (Fin d)) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin n => Measure.pi fun _ : Fin d => gaussianReal 0 1)
      (f := fun _ x => (toLp 2 x : EuclideanSpace ℝ (Fin d)))
      (hμ := fun _ => by rw [map_pi_eq_stdGaussian]; infer_instance)
      (fun _ => (WithLp.measurable_toLp 2 _).aemeasurable)
    simp_rw [map_pi_eq_stdGaussian] at h
    exact h
  have h := op_tail (E := EuclideanSpace ℝ (Fin d)) (n := n) hK (by rwa [finrank_euclideanSpace, Fintype.card_fin])
  rw [← hΦ, Φ.map_apply] at h
  refine (measure_mono fun X hX => ?_).trans h
  simp only [Op, mem_ofPred_eq, not_forall, not_le] at hX
  exact hX

theorem op_sure {n d : ℕ → ℕ} {c K : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hK : 0 ≤ K)
    (hd : ∀ᶠ k in atTop, (d k : ℝ) ≤ K * n k) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ} (hX : ∀ k, AEMeasurable (X k) μ)
    (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k)) :
    ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, Op (opConst K) (X k ω) := by
  classical
  let s (k : ℕ) : Set Ω := if c * k ≤ n k ∧ (d k : ℝ) ≤ K * n k then {ω | ¬ Op (opConst K) (X k ω)} else ∅
  have hs (k : ℕ) : μ (s k) ≤ ENNReal.ofReal (Real.exp (-c) ^ k) := by
    by_cases h : c * k ≤ n k ∧ (d k : ℝ) ≤ K * n k
    · simp only [s, if_pos h]
      refine (Measure.le_map_apply (hX k) {Y | ¬ Op (opConst K) Y}).trans ?_
      rw [hlaw]
      refine (op_measure hK h.2).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by linarith [h.1])
    · simp only [s, if_neg h, measure_empty, zero_le]
  have hsum : ∑' k, μ (s k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum] with ω hω
  filter_upwards [hω, hn, hd] with k h1 h2 h3
  simp only [s, if_pos (And.intro h2 h3), mem_ofPred_eq, not_not] at h1
  exact h1

end Projection.Law
#print axioms Projection.Law.op_sure
