import Tails
import Lower
import Pursuit.Merge
/-! One direction of a schedule: rank one prices, and the probability that two completions
of the same past both exceed a level. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The projection onto a unit vector. -/
def rank (u : Ev r) : Mt r := vecMulVec u.ofLp u.ofLp

theorem rank_psd (u : Ev r) : (rank u).PosSemidef := by
  have := posSemidef_vecMulVec_self_star u.ofLp
  simpa [rank] using this

theorem rank_act (u x : Ev r) : act (rank u) x = ⟪u, x⟫ • u := by
  ext i
  have h : act (rank u) x i = ∑ j, rank u i j * x j := rfl
  rw [h, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [rank, vecMulVec_apply, RCLike.inner_apply, conj_trivial]; ring

theorem rank_trace (u : Ev r) (M : Mt r) : (rank u * M).trace = ⟪u, act M u⟫ := by
  rw [Matrix.trace_mul_comm, rank, mul_vecMulVec, trace_vecMulVec, dotProduct_comm, dot_act]

theorem rank_second {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X : A → Ev r} (hX : MemLp X 2 ν) (u : Ev r) :
    (rank u * second ν X).trace = ∫ a, ⟪u, X a⟫ ^ 2 ∂ν := by
  rw [trace_second hX]
  refine integral_congr_ae (Eventually.of_forall fun a => ?_)
  simp only [rank_act, real_inner_smul_right, real_inner_comm (X a) u]; ring

/-- The tail of a score under a Gaussian law. -/
theorem gau_tail {M : Mt r} (hM : M.PosSemidef) {u : Ev r} (hv : 0 < ⟪u, act M u⟫) (c : ℝ) :
    (gau M).real {x | c < ⟪u, x⟫} = tail (c / Real.sqrt ⟪u, act M u⟫) := by
  obtain ⟨m, h1, h2⟩ := sq_tilt hM
  have e : gau M = (stdGaussian (Ev r)).map (act m) := by
    rw [← gau_one, gau_map PosSemidef.one h1, Matrix.mul_one, h2]
  have hn : ‖act m u‖ ^ 2 = ⟪u, act M u⟫ := by rw [← h2, act_mul, ← act_symm h1, real_inner_self_eq_norm_sq]
  have hs := Real.sqrt_pos.mpr hv
  have hn' : ‖act m u‖ = Real.sqrt ⟪u, act M u⟫ := by rw [← hn, Real.sqrt_sq (norm_nonneg _)]
  have hw : ‖(Real.sqrt ⟪u, act M u⟫)⁻¹ • act m u‖ = 1 := by
    rw [norm_smul, hn', norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel₀ hs.ne']
  have hm1 : MeasurableSet {x : Ev r | c < ⟪u, x⟫} := measurableSet_lt measurable_const (by fun_prop)
  rw [e, map_measureReal_apply (act m).continuous.measurable hm1, tail, ← score_law hw, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  congr 1
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, real_inner_smul_left]
  rw [← act_symm h1, div_lt_iff₀ hs, mul_comm (Real.sqrt _)⁻¹, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

/-- The probability of a violation given the past. -/
def after (Q : Mt r) (a : ℝ) (u b : Ev r) : ℝ := (gau Q).real {z | a < ⟪u, b + z⟫}

theorem after_set (a : ℝ) (u b : Ev r) : MeasurableSet {z : Ev r | a < ⟪u, b + z⟫} := measurableSet_lt measurable_const (by fun_prop)

theorem after_meas (Q : Mt r) (a : ℝ) (u : Ev r) : Measurable (after Q a u) := by
  have h : MeasurableSet {p : Ev r × Ev r | a < ⟪u, p.1 + p.2⟫} := measurableSet_lt measurable_const (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := gau Q) h).ennreal_toReal

theorem after_nonneg (Q : Mt r) (a : ℝ) (u b : Ev r) : 0 ≤ after Q a u b := measureReal_nonneg
theorem after_le (Q : Mt r) (a : ℝ) (u b : Ev r) : after Q a u b ≤ 1 := measureReal_le_one

theorem after_int (S Q : Mt r) (a : ℝ) (u : Ev r) : Integrable (fun b => after Q a u b ^ 2) (gau S) :=
  Integrable.mono' (integrable_const (1:ℝ)) ((after_meas Q a u).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun b => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (after_nonneg _ _ _ _) (after_le _ _ _ _))

/-- Both completions exceed the level only if their sum exceeds twice the level. -/
theorem after_pair {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) {u : Ev r} (hu : ‖u‖ = 1) (a : ℝ) :
    ∫ b, after Q a u b ^ 2 ∂(gau S) ≤ tail (2 * a / Real.sqrt (2 + 2 * ⟪u, act S u⟫)) := by
  let T : Set (Ev r × Ev r) := {p | 2 * a < ⟪u, (2:ℝ) • p.1 + p.2⟫}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hQ2 : (Q + Q).PosSemidef := hQ.add hQ
  have h2 : ((2:ℝ) • (1 : Mt r)).IsHermitian := by rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
  have e1 : (gau S).map (fun x => (2:ℝ) • x) = gau (((2:ℝ) • 1) * S * ((2:ℝ) • 1)) := by
    rw [← gau_map hS h2]
    congr 1; funext x; rw [act_smul, act_one]
  have hS4 : (((2:ℝ) • (1 : Mt r)) * S * ((2:ℝ) • 1)).PosSemidef := by have := hS.mul_mul_conjTranspose_same ((2:ℝ) • (1 : Mt r)); rwa [h2.eq] at this
  have e2 : (((2:ℝ) • (1 : Mt r)) * S * ((2:ℝ) • 1)) = (4:ℝ) • S := by
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]; norm_num
  have hact (A B : Mt r) (x : Ev r) : act (A + B) x = act A x + act B x := by rw [act, map_add]; rfl
  have e3 : ⟪u, act ((4:ℝ) • S + (Q + Q)) u⟫ = 2 + 2 * ⟪u, act S u⟫ := by
    have h3 : ⟪u, act S u⟫ + ⟪u, act Q u⟫ = 1 := by rw [← inner_add_right, ← hact, h, act_one, real_inner_self_eq_norm_sq, hu]; norm_num
    rw [hact, hact, act_smul, inner_add_right, inner_add_right, real_inner_smul_right]; linarith
  have h0 : 0 ≤ ⟪u, act S u⟫ := act_nonneg hS u
  have hsum : ((gau S).prod (gau (Q + Q))).real T = tail (2 * a / Real.sqrt (2 + 2 * ⟪u, act S u⟫)) := by
    have hm : Measurable fun p : Ev r × Ev r => (2:ℝ) • p.1 + p.2 := by fun_prop
    have hset : MeasurableSet {x : Ev r | 2 * a < ⟪u, x⟫} := measurableSet_lt measurable_const (by fun_prop)
    have hlaw : ((gau S).prod (gau (Q + Q))).map (fun p : Ev r × Ev r => (2:ℝ) • p.1 + p.2) = gau ((4:ℝ) • S + (Q + Q)) := by
      rw [← e2, ← gau_conv hS4 hQ2, ← e1, Measure.conv]
      have h4 := Measure.map_prod_map (gau S) (gau (Q + Q)) (measurable_const_smul (2:ℝ) : Measurable fun x : Ev r => (2:ℝ) • x) measurable_id
      rw [Measure.map_id] at h4
      rw [h4, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [← e3, ← gau_tail ((e2 ▸ hS4).add hQ2) (by rw [e3]; linarith), ← hlaw, map_measureReal_apply hm hset]; rfl
  have hb (b : Ev r) : after Q a u b ^ 2 ≤ (gau (Q + Q)).real (Prod.mk b ⁻¹' T) := by
    have hm : Measurable fun p : Ev r × Ev r => p.1 + p.2 := by fun_prop
    rw [← gau_conv hQ hQ, Measure.conv, map_measureReal_apply hm (measurable_prodMk_left hT), sq, after, ← measureReal_prod_prod]
    refine measureReal_mono fun p hp => ?_
    have h1 : a < ⟪u, b + p.1⟫ := hp.1
    have h2 : a < ⟪u, b + p.2⟫ := hp.2
    show 2 * a < ⟪u, (2:ℝ) • b + (p.1 + p.2)⟫
    rw [inner_add_right] at h1 h2
    rw [inner_add_right, inner_add_right, real_inner_smul_right]; linarith
  rw [← hsum]
  have h5 : ((gau S).prod (gau (Q + Q))).real T = ∫ b, (gau (Q + Q)).real (Prod.mk b ⁻¹' T) ∂(gau S) := by
    rw [Measure.real, Measure.prod_apply hT, ← integral_toReal (measurable_measure_prodMk_left hT).aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
    rfl
  rw [h5]
  refine integral_mono (after_int S Q a u) ?_ hb
  refine Integrable.mono' (integrable_const (1:ℝ)) (measurable_measure_prodMk_left hT).ennreal_toReal.aestronglyMeasurable (Eventually.of_forall fun b => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one

/-- **The bound for two normals with a given correlation.** -/
theorem pair_tail {a q : ℝ} (ha : 0 ≤ a) (h0 : 0 ≤ q) (h1 : q ≤ 1) : tail (2 * a / Real.sqrt (2 + 2 * q)) ≤ tail a * Real.exp (-(a ^ 2 * (1 - q) / 4)) := by
  have h2 : 0 < 2 + 2 * q := by linarith
  have hs := Real.sqrt_pos.mpr h2
  have h3 : a ≤ 2 * a / Real.sqrt (2 + 2 * q) := by
    rw [le_div_iff₀ hs]
    have : Real.sqrt (2 + 2 * q) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    nlinarith
  refine (tail_shift h3).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (tail_nonneg a))
  rw [div_pow, Real.sq_sqrt h2.le, neg_le_neg_iff]
  have h4 : (2 * a) ^ 2 / (2 + 2 * q) - a ^ 2 = a ^ 2 * (1 - q) / (1 + q) := by field_simp; ring
  rw [h4, div_div]
  exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg a) (by linarith)) (by linarith) (by linarith)
end Multi
#print axioms Multi.after_pair
