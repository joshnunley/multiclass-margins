import Close
import Pursuit.Costform
import Pursuit.OpSure
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Prokhorov
/-! Frames whose rows are close to the cones give, in the limit, a law on the cones that passes every
compatible pair. This decides the threshold for a weak loss. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix TopologicalSpace
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The marks of a label array. -/
def tags {n : ℕ} (l : Fin n → Fin (r + 1)) (i : Fin n) : Ev (r + 1) := tag (l i)

theorem tag_norm (i : Fin (r + 1)) : ‖tag i‖ = 1 := by simp [tag]

theorem sample_moment {n d : ℕ} [NeZero n] {M : ℝ} {X : Fin n → Fin d → ℝ} (hX : Op M X) (l : Fin n → Fin (r + 1))
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) :
    ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(emp (sample (tags l) U X)) ≤ ENNReal.ofReal (1 + M ^ 2 * r) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [lintegral_emp _ (by fun_prop), Fintype.card_fin, ← ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  have h1 := score_energy hX U
  rw [vec_frame hU, Real.sq_sqrt (Nat.cast_nonneg r)] at h1
  have h2 : ∑ i, ‖sample (tags l) U X i‖ ^ 2 ≤ n * (1 + M ^ 2 * r) := by
    have h3 (i : Fin n) : ‖sample (tags l) U X i‖ ^ 2 = 1 + ‖(toLp 2 (Uᵀ *ᵥ X i) : Ev r)‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖tag (l i)‖ ^ 2 + _ = _
      rw [tag_norm, one_pow]; rfl
    simp_rw [h3]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    linarith
  calc (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (∑ i, ‖sample (tags l) U X i‖ ^ 2)
      ≤ (n : ℝ≥0∞)⁻¹ * ENNReal.ofReal (n * (1 + M ^ 2 * r)) := by gcongr
    _ = ENNReal.ofReal (1 + M ^ 2 * r) := by
      rw [ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast, ← mul_assoc,
        ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n), one_mul]

/-- Laws of bounded energy have a convergent subsequence. -/
theorem extract {T : Type*} [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T] [ProperSpace T] [SecondCountableTopology T]
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (q : ℕ → ProbabilityMeasure T) (hq : ∀ j, ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(q j : Measure T) ≤ C) :
    ∃ (ν : ProbabilityMeasure T) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 ν) ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ν : Measure T) ≤ C := by
  have ht : IsTightMeasureSet {π : Measure T | ∃ j, π = q j} := by
    refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
    have a3 : Tendsto (fun R : ℝ => C / ENNReal.ofReal (R ^ 2)) atTop (𝓝 0) := by
      have h : Tendsto (fun R : ℝ => C / ENNReal.ofReal (R ^ 2)) atTop (𝓝 (C / ⊤)) :=
        ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop two_ne_zero)) (Or.inr hC)
      simpa using h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a3 (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    refine iSup₂_le fun π hπ => ?_
    obtain ⟨j, rfl⟩ := hπ
    rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    refine le_trans ?_ (hq j)
    refine le_trans ?_ (mul_meas_ge_le_lintegral (μ := (q j : Measure T)) (f := fun x : T => ENNReal.ofReal (‖x‖ ^ 2)) (by fun_prop) (ENNReal.ofReal (R ^ 2)))
    gcongr with x
    intro hx
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hR.le (le_of_lt hx) 2)
  have hK := isCompact_closure_of_isTightMeasureSet (S := {π : ProbabilityMeasure T | ∃ j, π = q j})
    (ht.subset (by rintro _ ⟨π, ⟨j, rfl⟩, rfl⟩; exact ⟨j, rfl⟩))
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure T)
  obtain ⟨ν, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := q) fun k => subset_closure ⟨k, rfl⟩
  refine ⟨ν, φ, hφ, hlim, ?_⟩
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μs := fun j => ((q ∘ φ) j : Measure T))
    (continuous_norm.pow 2) (fun x => sq_nonneg _) fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun a ha => by
    obtain ⟨j, hj⟩ := ha.exists
    exact hj.trans (hq (φ j))

variable (Δ : Simplex r)

/-- The average capped distance to the cones. -/
def soft {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, chip Δ t (l i) (toLp 2 (Uᵀ *ᵥ X i))

theorem avg_soft {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    avg (prize Δ t) (tags l) X U = -soft Δ t l X U := by
  rw [avg, soft, ← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => prize_tag Δ t (l i) _

theorem soft_nonneg {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    0 ≤ soft Δ t l X U := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => chip_nonneg Δ _ _ _)

variable (hr : 0 < r) (W : Systems r (coin r)) {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]
  {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
  (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (hσ : ∀ k, Projection.Rotation.Invariant (σ k))
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {l : ∀ k, Ω → Fin (n k) → Fin (r + 1)} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k))
  (formula_holds : ∀ (L B : ℝ) (H : Joint (Ev (r + 1)) r → ℝ), BL L B H → ∀ᵐ ω ∂μ,
    Tendsto (logZ σ H (fun k => tags (l k ω)) fun k => X k ω) atTop (𝓝 (formula α (coin r) H)))

/-- A law of finite second moment on the cones that passes every compatible pair. -/
structure Supported (u t : ℝ) (ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)) : Prop where
  moment : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤
  cones : ∫ x, prize Δ t x ∂(ν : Measure (Joint (Ev (r + 1)) r)) = 0
  prices : ∀ S : Sched r, (W.sys S).least u ν ≤ ENNReal.ofReal S.budget

include hc hn hα hd hu hσ hX hlaw formula_holds

/-- Frames whose average capped distance tends to zero give a law on the cones. -/
theorem supported (t : ℝ) : ∀ᵐ ω ∂μ, ∀ φ : ℕ → ℕ, StrictMono φ → ∀ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ,
    (∀ j, (U j)ᵀ * U j = 1) → Tendsto (fun j => soft Δ t (l (φ j) ω) (X (φ j) ω) (U j)) atTop (𝓝 0) →
      ∃ ν, Supported Δ W u t ν := by
  have hK : (0:ℝ) ≤ 2 / α := by positivity
  filter_upwards [possible_laws_cost hc hn hα hd hu hσ hX hlaw formula_holds W,
    op_sure hc hn hK ((dims hα hd).mono fun k h => h.2) hX hlaw] with ω h1 h2 φ hφ U hU h3
  obtain ⟨N, hN⟩ := eventually_atTop.mp h2
  have hφN (j : ℕ) : N ≤ φ (j + N) := (Nat.le_add_left N j).trans (hφ.id_le _)
  let q (j : ℕ) : ProbabilityMeasure (Joint (Ev (r + 1)) r) :=
    empP (sample (tags (l (φ (j + N)) ω)) (U (j + N)) (X (φ (j + N)) ω))
  obtain ⟨ν, ψ, hψ, hlim, hν⟩ := extract (C := ENNReal.ofReal (1 + opConst (2 / α) ^ 2 * r)) ENNReal.ofReal_ne_top q
    fun j => sample_moment (hN _ (hφN j)) _ (hU _)
  refine ⟨ν, ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hν, ?_, ?_⟩⟩
  · have hH := prize_BL Δ t
    let f : BoundedContinuousFunction (Joint (Ev (r + 1)) r) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (prize Δ t) hH.lipschitz.continuous 1 hH.bdd
    have h4 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim f
    have h5 : Tendsto (fun j => -soft Δ t (l (φ (ψ j + N)) ω) (X (φ (ψ j + N)) ω) (U (ψ j + N))) atTop
        (𝓝 (∫ x, prize Δ t x ∂(ν : Measure (Joint (Ev (r + 1)) r)))) :=
      h4.congr fun j => (avg_emp hH _ _ _).trans (avg_soft Δ t _ _ _)
    have h6 := (h3.comp ((tendsto_add_atTop_nat N).comp hψ.tendsto_atTop)).neg
    rw [neg_zero] at h6
    exact tendsto_nhds_unique h5 h6
  · have h7 := (h1 ν).out 0 2
    exact h7.mpr ⟨fun j => φ (ψ j + N), fun a b hab => hφ (Nat.add_lt_add_right (hψ hab) N), fun j => U (ψ j + N), fun j => hU _, hlim⟩

/-- If the limiting maximum is not negative, there is a law on the cones. -/
theorem supported_of (t : ℝ) (h : 0 ≤ ⨅ S : Sched r, W.reward u (prize Δ t) S) : ∃ ν, Supported Δ W u t ν := by
  obtain ⟨ω, h1, h2⟩ := ((maximum_formula hc hn hα hd hu hσ hX hlaw formula_holds W (prize_BL Δ t)).and
    (supported Δ W hc hn hα hd hu hσ hX hlaw formula_holds t)).exists
  have hne (k : ℕ) : Nonempty {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1} := by
    obtain ⟨U, hU⟩ := (hσ k).frame.exists; exact ⟨⟨U, hU⟩⟩
  have h3 (k : ℕ) : ∃ U : {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1},
      top (prize Δ t) (fun k => tags (l k ω)) (fun k => X k ω) k - 1 / ((k:ℝ) + 1) < avg (prize Δ t) (tags (l k ω)) (X k ω) U.1 :=
    exists_lt_of_lt_ciSup (sub_lt_self _ (by positivity))
  choose U hU using h3
  refine h2 id strictMono_id (fun k => (U k).1) (fun k => (U k).2) ?_
  have h4 := (h1.sub tendsto_one_div_add_atTop_nhds_zero_nat).neg
  rw [sub_zero] at h4
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun k => ha.trans_le (soft_nonneg Δ t _ _ _), fun a ha => ?_⟩
  filter_upwards [h4.eventually (gt_mem_nhds (show -(⨅ S : Sched r, W.reward u (prize Δ t) S) < a by linarith))] with k h5
  have h6 := hU k
  rw [avg_soft] at h6
  have h5' : -(top (prize Δ t) (fun k => tags (l k ω)) (fun k => X k ω) k - 1 / ((k:ℝ) + 1)) < a := h5
  show soft Δ t (l k ω) (X k ω) (U k).1 < a
  linarith

/-- **Below the threshold no frame is close to the cones.** -/
theorem soft_below {t : ℝ} (h : u ^ 2 < deltaAll Δ hr W t) : ∃ ε > 0, ∀ᵐ ω ∂μ, ∀ᶠ k in atTop,
    ∀ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 → ε ≤ soft Δ t (l k ω) (X k ω) U := by
  have hR : ⨅ S : Sched r, W.reward u (prize Δ t) S < 0 := by
    by_contra hneg
    obtain ⟨ν, hν⟩ := supported_of Δ W hc hn hα hd hu hσ hX hlaw formula_holds t (not_lt.mp hneg)
    exact absurd (all_le_law Δ hr W hν.cones hν.prices) (not_le.mpr h)
  refine ⟨-(⨅ S : Sched r, W.reward u (prize Δ t) S) / 2, by linarith, ?_⟩
  filter_upwards [maximum_formula hc hn hα hd hu hσ hX hlaw formula_holds W (prize_BL Δ t)] with ω h1
  filter_upwards [h1.eventually (gt_mem_nhds (show _ < (⨅ S : Sched r, W.reward u (prize Δ t) S) / 2 by linarith))] with k h2 U hU
  have h3 : avg (prize Δ t) (tags (l k ω)) (X k ω) U ≤ top (prize Δ t) (fun k => tags (l k ω)) (fun k => X k ω) k := by
    refine le_ciSup (f := fun U : {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1} => avg (prize Δ t) (tags (l k ω)) (X k ω) U.1) ⟨0, ?_⟩ ⟨U, hU⟩
    rintro _ ⟨V, rfl⟩
    simp only [avg_soft]
    exact neg_nonpos.mpr (soft_nonneg Δ t _ _ _)
  rw [avg_soft] at h3
  linarith

/-- **At or above the threshold there is a law on the cones.** -/
theorem supported_above {t : ℝ} (hu0 : 0 < u) (h : deltaAll Δ hr W t ≤ u ^ 2) : ∃ ν, Supported Δ W u t ν :=
  supported_of Δ W hc hn hα hd hu hσ hX hlaw formula_holds t (le_ciInf fun S => reward_nonneg Δ hr W hu0 h S)
end Multi
#print axioms Multi.soft_below
#print axioms Multi.supported_above
