import Rank
import Rare
/-! **One competitor suffices.** For every schedule there is a price for which every displacement
that meets a large negative margin costs at least a constant times the probability of one violation. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

section Hilbert
variable {Ω : Type*} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X Z : Ω → Ev r}

/-- The predictor as an element of the Hilbert space. -/
def pred (hG : G ≤ mΩ) (hX : MemLp X 2 μ) : Lp (Ev r) 2 μ := (cond_memLp hG hX).toLp _

theorem pred_inner (hG : G ≤ mΩ) (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) (hm : AEStronglyMeasurable[G] Z μ) :
    ⟪hZ.toLp Z, pred hG hX⟫ = ⟪hZ.toLp Z, hX.toLp X⟫ := by
  have h := res_orth hG hX hZ hm
  rw [pred, inner_toLp hZ (cond_memLp hG hX), inner_toLp hZ hX, eq_comm, ← sub_eq_zero,
    ← integral_sub (ip_int hZ hX) (ip_int hZ (cond_memLp hG hX)), ← h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply, inner_sub_right])

theorem pred_cross (hG : G ≤ mΩ) (hG' : G' ≤ mΩ) (h : G ≤ G') (hX : MemLp X 2 μ) (hZ : MemLp Z 2 μ) :
    ⟪pred hG hX, pred hG' hZ - pred hG hZ⟫ = 0 := by
  have hm : AEStronglyMeasurable[G] (μ[X | G]) μ := stronglyMeasurable_condExp.aestronglyMeasurable
  rw [inner_sub_right, pred, pred_inner hG' hZ (cond_memLp hG hX) (hm.mono h), pred_inner hG hZ (cond_memLp hG hX) hm, sub_self]

theorem pred_step (hG : G ≤ mΩ) (hG' : G' ≤ mΩ) (h : G ≤ G') (hX : MemLp X 2 μ) :
    ‖pred hG' hX - pred hG hX‖ ^ 2 = ‖hX.toLp X - pred hG hX‖ ^ 2 - ‖hX.toLp X - pred hG' hX‖ ^ 2 := by
  have h1 : ⟪hX.toLp X - pred hG' hX, pred hG' hX - pred hG hX⟫ = 0 := by
    have a1 := pred_inner hG' hX (cond_memLp hG' hX) (stronglyMeasurable_condExp.aestronglyMeasurable)
    have a2 := pred_inner hG' hX (cond_memLp hG hX) ((stronglyMeasurable_condExp.aestronglyMeasurable).mono h)
    change ⟪pred hG' hX, _⟫ = ⟪pred hG' hX, _⟫ at a1
    change ⟪pred hG hX, _⟫ = ⟪pred hG hX, _⟫ at a2
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm, ← a1, real_inner_comm (pred hG hX), ← a2, real_inner_comm (pred hG hX)]
    ring
  have h2 : hX.toLp X - pred hG hX = (hX.toLp X - pred hG' hX) + (pred hG' hX - pred hG hX) := by abel
  rw [h2, norm_add_sq_real, h1]; ring

theorem pred_first (hG : G ≤ mΩ) (hX : MemLp X 2 μ) :
    ‖pred hG hX‖ ^ 2 = ‖hX.toLp X‖ ^ 2 - ‖hX.toLp X - pred hG hX‖ ^ 2 := by
  have a1 := pred_inner hG hX (cond_memLp hG hX) (stronglyMeasurable_condExp.aestronglyMeasurable)
  change ⟪pred hG hX, pred hG hX⟫ = ⟪pred hG hX, _⟫ at a1
  rw [real_inner_self_eq_norm_sq] at a1
  rw [norm_sub_sq_real, real_inner_comm, ← a1]; ring

theorem pred_known (hG : G ≤ mΩ) (hX : MemLp X 2 μ) (hm : AEStronglyMeasurable[G] X μ) : pred hG hX = hX.toLp X := by
  have h : μ[X | G] =ᵐ[μ] X := condExp_of_aestronglyMeasurable' hG hm (hX.integrable one_le_two)
  exact (MemLp.toLp_eq_toLp_iff _ _).mpr h

theorem pred_gap (hG : G ≤ mΩ) (hX : MemLp X 2 μ) : ‖hX.toLp X - pred hG hX‖ ^ 2 = ∫ ω, ‖(X - μ[X | G]) ω‖ ^ 2 ∂μ := by
  rw [pred, ← MemLp.toLp_sub hX (cond_memLp hG hX), ← real_inner_self_eq_norm_sq, inner_toLp (res_memLp hG hX) (res_memLp hG hX)]
  simp_rw [real_inner_self_eq_norm_sq]

/-- The predictor of one coordinate. -/
theorem rank_gap (hG : G ≤ mΩ) {u : Ev r} (hu : ‖u‖ = 1) (hX : MemLp X 2 μ) (hY : MemLp (fun ω => -act (rank u) (X ω)) 2 μ) :
    ‖hY.toLp _ - pred hG hY‖ ^ 2 = (rank u * second μ (X - μ[X | G])).trace := by
  have hi := hX.integrable one_le_two
  rw [pred_gap, rank_second (res_memLp hG hX)]
  have h1 := (-(act (rank u))).comp_condExp_comm (m := G) hi
  refine integral_congr_ae ?_
  filter_upwards [h1] with ω h
  have h2 : (μ[fun ω => -act (rank u) (X ω) | G]) ω = -act (rank u) ((μ[X | G]) ω) := h.symm
  rw [Pi.sub_apply, h2, Pi.sub_apply, neg_sub_neg, ← map_sub, rank_act, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, ← neg_sub, inner_neg_right, neg_sq]
end Hilbert

/-- Summation by parts. -/
theorem abel (w e : ℕ → ℝ) (n : ℕ) : ∑ i ∈ Finset.range (n + 1), w i * (e i - e (i + 1)) =
    w 0 * e 0 + ∑ i ∈ Finset.range n, (w (i + 1) - w i) * e (i + 1) - w n * e (n + 1) := by
  induction n with
  | zero => simp; ring
  | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ n]; ring

variable (Δ : Simplex r) {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C (coin r) μ)

/-- The normal of a facet on the violations of one label. -/
def viol (l j : Fin (r + 1)) (a : ℝ) (i : Fin (r + 1)) (z : Ev r) : Ev r := if i = l then {z : Ev r | a < ⟪face Δ l j, z⟫}.indicator (fun _ => face Δ l j) z else 0

theorem viol_meas (l j : Fin (r + 1)) (a : ℝ) (i : Fin (r + 1)) : Measurable (viol Δ l j a i) := by
  have h : MeasurableSet {z : Ev r | a < ⟪face Δ l j, z⟫} := measurableSet_lt measurable_const (by fun_prop)
  unfold viol
  by_cases hi : i = l
  · simp only [if_pos hi]; exact measurable_const.indicator h
  · simp only [if_neg hi]; exact measurable_const

theorem viol_le {l j : Fin (r + 1)} (hj : j ≠ l) (a : ℝ) (i : Fin (r + 1)) (z : Ev r) : ‖viol Δ l j a i z‖ ≤ 1 := by
  rw [viol]
  split_ifs with h
  · refine (norm_indicator_le_norm_self _ _).trans (face_norm Δ hj).le
  · simp

/-- The violations at the end of the path. -/
def bad (l j : Fin (r + 1)) (a : ℝ) (ω : Ω) : Ev r := viol Δ l j a (lab (Y.mark ω)) (Y.B 1 ω)

theorem bad_told (l j : Fin (r + 1)) (a : ℝ) : Measurable[Y.F 1] (bad Δ Y l j a) := by
  have h1 : Measurable[Y.F 1] fun ω => (Y.mark ω, Y.B 1 ω) := (Y.mark_meas.mono (Y.F.mono zero_le_one) le_rfl).prodMk (Y.adapted 1 zero_le_one le_rfl)
  have h2 : Measurable fun p : Ev (r + 1) × Ev r => viol Δ l j a (lab p.1) p.2 := label_meas (f := viol Δ l j a) (viol_meas Δ l j a)
  have e : bad Δ Y l j a = (fun p : Ev (r + 1) × Ev r => viol Δ l j a (lab p.1) p.2) ∘ fun ω => (Y.mark ω, Y.B 1 ω) := rfl
  rw [e]; exact h2.comp h1

theorem bad_L {l j : Fin (r + 1)} (hj : j ≠ l) (a : ℝ) : MemLp (bad Δ Y l j a) 2 μ :=
  MemLp.of_bound ((bad_told Δ Y l j a).mono (Y.F.le 1) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall fun _ => viol_le Δ hj a _ _)

/-- The predictor of the violations. -/
theorem bad_pred (l j : Fin (r + 1)) (hj : j ≠ l) (a : ℝ) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    μ[bad Δ Y l j a | Y.F s] =ᵐ[μ] fun ω => if lab (Y.mark ω) = l then after (1 - C.S s) a (face Δ l j) (Y.B s ω) • face Δ l j else 0 := by
  let Ψ (p : (Ev (r + 1) × Ev r) × Ev r) : Ev r := viol Δ l j a (lab p.1.1) (p.1.2 + p.2)
  have hΨ : Measurable Ψ := by
    have h2 : Measurable fun p : Ev (r + 1) × Ev r => viol Δ l j a (lab p.1) p.2 := label_meas (f := viol Δ l j a) (viol_meas Δ l j a)
    have e : Ψ = (fun p : Ev (r + 1) × Ev r => viol Δ l j a (lab p.1) p.2) ∘ fun p : (Ev (r + 1) × Ev r) × Ev r => (p.1.1, p.1.2 + p.2) := rfl
    rw [e]; exact h2.comp (by fun_prop)
  have hZ : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hlaw := Y.law s 1 h0 h1 le_rfl
  rw [C.last] at hlaw
  have e1 : (fun ω => Ψ ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω)) = bad Δ Y l j a := by
    funext ω; simp only [Ψ, bad, Pi.sub_apply, add_sub_cancel]
  have h2 := cond_fresh (Y.F.le s) hZ hd (Y.indep s 1 h0 h1 le_rfl) hlaw hΨ.stronglyMeasurable (by rw [e1]; exact (bad_L Δ Y hj a).integrable one_le_two)
  rw [e1] at h2
  refine h2.trans (Eventually.of_forall fun ω => ?_)
  simp only [Ψ, viol]
  split_ifs with hl
  · have e2 : (fun x => {z : Ev r | a < ⟪face Δ l j, z⟫}.indicator (fun _ => face Δ l j) (Y.B s ω + x)) =
        {z : Ev r | a < ⟪face Δ l j, Y.B s ω + z⟫}.indicator fun _ => face Δ l j := by funext x; rfl
    rw [e2, integral_indicator_const _ (after_set a _ _)]; rfl
  · simp

/-- **The energy of the predictor of the violations.** -/
theorem bad_energy (hC : C.S 0 = 0) {l j : Fin (r + 1)} (hj : j ≠ l) {a : ℝ} (ha : 0 ≤ a) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ‖pred (Y.F.le s) (bad_L Δ Y hj a)‖ ^ 2 ≤ ((r:ℝ) + 1)⁻¹ * tail a * Real.exp (-(a ^ 2 * (1 - ⟪face Δ l j, act (C.S s) (face Δ l j)⟫) / 8)) ^ 2 := by
  have hu := face_norm Δ hj
  set u := face Δ l j with hud
  have hS := past_psd hC h0 h1
  have hQ := next_psd (C := C) h0 h1
  have e1 : ‖pred (Y.F.le s) (bad_L Δ Y hj a)‖ ^ 2 = ∫ ω, (fun (i : Fin (r + 1)) (p : Ev r × Ev r) => if i = l then after (1 - C.S s) a u p.1 ^ 2 else 0) (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω) ∂μ := by
    rw [pred, ← real_inner_self_eq_norm_sq, inner_toLp (cond_memLp (Y.F.le s) (bad_L Δ Y hj a)) (cond_memLp (Y.F.le s) (bad_L Δ Y hj a))]
    refine integral_congr_ae ?_
    filter_upwards [bad_pred Δ Y l j hj a h0 h1] with ω h
    rw [h, real_inner_self_eq_norm_sq]
    split_ifs with hl
    · rw [norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
    · simp
  have hm (i : Fin (r + 1)) : Measurable fun p : Ev r × Ev r => if i = l then after (1 - C.S s) a u p.1 ^ 2 else 0 := by
    split_ifs
    · exact ((after_meas _ a u).comp measurable_fst).pow_const 2
    · exact measurable_const
  have hi (i : Fin (r + 1)) : Integrable (fun p : Ev r × Ev r => if i = l then after (1 - C.S s) a u p.1 ^ 2 else 0) ((gau (C.S s)).prod (gau (1 - C.S s))) := by
    split_ifs
    · exact (after_int (C.S s) (1 - C.S s) a u).comp_fst _
    · exact integrable_zero _ _ _
  rw [e1, (mean_parts Y hC h0 h1 hm hi).2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_eq_single l (fun i _ hne => by simp [hne]) (by simp)]
  simp only [if_true]
  rw [integral_fun_fst (fun b => after (1 - C.S s) a u b ^ 2), probReal_univ, one_smul]
  have h2 := after_pair hS hQ (add_sub_cancel _ _) hu a
  have hq0 : 0 ≤ ⟪u, act (C.S s) u⟫ := act_nonneg hS u
  have hq1 : ⟪u, act (C.S s) u⟫ ≤ 1 := by
    have h3 := act_nonneg hQ u
    have h4 : act (1 - C.S s) u = u - act (C.S s) u := by
      have : act (1 - C.S s) u = act 1 u - act (C.S s) u := by rw [act, map_sub]; rfl
      rw [this, act_one]
    rw [h4, inner_sub_right, real_inner_self_eq_norm_sq, hu] at h3; linarith
  refine (h2.trans (pair_tail ha hq0 hq1)).trans (le_of_eq ?_)
  rw [← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- The variance of a score at a date. -/
def seen (C : Clock r) (u : Ev r) (s : ℝ) : ℝ := ⟪u, act (C.S s) u⟫

theorem act_sub (A B : Mt r) (x : Ev r) : act (A - B) x = act A x - act B x := by rw [act, map_sub]; rfl

theorem seen_mono (C : Clock r) (u : Ev r) {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : seen C u s ≤ seen C u t := by
  have := act_nonneg (C.mono s t h0 h h1) u
  rw [act_sub, inner_sub_right] at this
  unfold seen; linarith

theorem seen_zero (hC : C.S 0 = 0) (u : Ev r) : seen C u 0 = 0 := by simp [seen, hC, act]
theorem seen_one (C : Clock r) {u : Ev r} (hu : ‖u‖ = 1) : seen C u 1 = 1 := by rw [seen, C.last, act_one, real_inner_self_eq_norm_sq, hu]; norm_num

theorem seen_cont (C : Clock r) (u : Ev r) : ContinuousOn (seen C u) (Icc 0 1) := by
  have h : Continuous fun M : Mt r => ⟪u, act M u⟫ := by simp_rw [inner_act']; fun_prop
  exact h.comp_continuousOn C.cont

/-- The weight of a score with a given variance. -/
def wt (a x : ℝ) : ℝ := Real.exp (-(a ^ 2 * (1 - x) / 8))

theorem wt_pos (a x : ℝ) : 0 < wt a x := Real.exp_pos _
theorem wt_mono (a : ℝ) {x y : ℝ} (h : x ≤ y) : wt a x ≤ wt a y := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg a, mul_le_mul_of_nonneg_left h (sq_nonneg a)])
theorem wt_le (a : ℝ) {x : ℝ} (h : x ≤ 1) : wt a x ≤ 1 := Real.exp_le_one_iff.mpr (by have := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h); linarith)

/-- The price in one direction, with a small floor. -/
def lone (C : Clock r) (u : Ev r) (a : ℝ) {ε : ℝ} (hε : 0 < ε) : Price r where
  K s := wt a (seen C u s) • rank u + ε • 1
  pos := by rw [add_comm]; exact (PosDef.one.smul hε).add_posSemidef ((rank_psd u).smul (wt_pos _ _).le)
  mono s t h0 h h1 := by
    rw [add_sub_add_right_eq_sub, ← sub_smul]
    exact (rank_psd u).smul (sub_nonneg.mpr (wt_mono a (seen_mono C u h0 h h1)))
  cont := by
    have h : Continuous (wt a) := by unfold wt; fun_prop
    exact ((h.comp_continuousOn (seen_cont C u)).smul continuousOn_const).add continuousOn_const

/-- One step of the budget. -/
theorem wt_step {a x y : ℝ} (hxy : x ≤ y) (h : a ^ 2 / 8 * (y - x) ≤ 1) : a ^ 2 / 16 * (wt a y * (y - x)) ≤ wt a y - wt a x := by
  have h0 : 0 ≤ a ^ 2 / 8 * (y - x) := mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
  have e : wt a x = wt a y * Real.exp (-(a ^ 2 / 8 * (y - x))) := by rw [wt, wt, ← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-(a ^ 2 / 8 * (y - x))) ≤ 1 - a ^ 2 / 8 * (y - x) / 2 := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by linarith) (Real.add_one_le_exp _)).trans ?_
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [e]
  have := mul_le_mul_of_nonneg_left h1 (wt_pos a y).le
  linarith

/-- **The budget of the price in one direction.** -/
theorem lone_budget (hC : C.S 0 = 0) {u : Ev r} (hu : ‖u‖ = 1) {a : ℝ} (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    budget C (lone C u a hε) ≤ 16 / a ^ 2 + r * ε := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (seen_cont C u)
  rw [Metric.uniformContinuousOn_iff_le] at huc
  obtain ⟨δ, hδ, h⟩ := huc (8 / a ^ 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0:ℝ) < n := (one_div_pos.mpr hδ).trans hn
  have hn' : 0 < n := by exact_mod_cast hn0
  refine (budget_le_grid _ hn').trans ?_
  let x (i : ℕ) : ℝ := seen C u ((i:ℝ) / n)
  have hstep (i : ℕ) (hi : i < n) : x i ≤ x (i + 1) ∧ a ^ 2 / 8 * (x (i + 1) - x i) ≤ 1 := by
    have b0 := frac_mem hn' hi.le
    have b1 := frac_mem hn' (Nat.succ_le_of_lt hi)
    have b2 := frac_mono n (Nat.le_succ i)
    refine ⟨seen_mono C u b0.1 b2 b1.2, ?_⟩
    have h2 := h _ b1 _ b0 (by
      have e : ((i + 1 : ℕ) : ℝ) / n - (i:ℝ) / n = 1 / n := by push_cast; ring
      rw [Real.dist_eq, e, abs_of_pos (by positivity)]
      rw [div_lt_iff₀ hδ] at hn; rw [div_le_iff₀ hn0]; linarith)
    rw [Real.dist_eq] at h2
    have h3 := (le_abs_self _).trans h2
    rw [le_div_iff₀ (by positivity)] at h3
    show a ^ 2 / 8 * (seen C u (((i + 1 : ℕ) : ℝ) / n) - seen C u ((i:ℝ) / n)) ≤ 1
    linarith
  have hK (s : ℝ) : (lone C u a hε).K s = wt a (seen C u s) • rank u + ε • 1 := rfl
  have e1 (i : ℕ) : (((lone C u a hε).K (((i + 1 : ℕ) : ℝ) / n) - (lone C u a hε).K ((i:ℝ) / n)) * (1 - C.S ((i:ℝ) / n))).trace =
      (wt a (x (i + 1)) - wt a (x i)) * (1 - x i) := by
    rw [hK, hK, add_sub_add_right_eq_sub, ← sub_smul, Matrix.smul_mul, Matrix.trace_smul, rank_trace, act_sub, act_one, inner_sub_right,
      real_inner_self_eq_norm_sq, hu, smul_eq_mul, one_pow]
    rfl
  have e0 : ((lone C u a hε).K 0 * 1).trace = wt a (x 0) + r * ε := by
    have hx0 : x 0 = seen C u 0 := by simp only [x, Nat.cast_zero, zero_div]
    rw [hK, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, hx0]
    have h2 := rank_trace u 1
    rw [Matrix.mul_one, act_one, real_inner_self_eq_norm_sq, hu] at h2
    rw [h2]; simp [mul_comm]
  have hx0 : x 0 = 0 := by simp only [x, Nat.cast_zero, zero_div]; exact seen_zero hC u
  have hxn : x n = 1 := by simp only [x]; rw [frac_last hn']; exact seen_one C hu
  rw [budGrid, e0]
  simp_rw [e1]
  have key (m : ℕ) (hm : m ≤ n) : a ^ 2 / 16 * (wt a (x 0) + ∑ i ∈ Finset.range m, (wt a (x (i + 1)) - wt a (x i)) * (1 - x i) - wt a (x m) * (1 - x m)) ≤ wt a (x m) := by
    induction m with
    | zero => rw [hx0]; simp [(wt_pos a 0).le]
    | succ m ih =>
      have h3 := ih (Nat.le_of_succ_le hm)
      obtain ⟨h4, h5⟩ := hstep m hm
      have h6 := wt_step h4 h5
      rw [Finset.sum_range_succ]
      have h7 : (wt a (x (m + 1)) - wt a (x m)) * (1 - x m) = wt a (x (m + 1)) * (1 - x (m + 1)) - wt a (x m) * (1 - x m) + wt a (x (m + 1)) * (x (m + 1) - x m) := by ring
      rw [h7]; linarith
  have h8 := key n le_rfl
  rw [hxn, sub_self, mul_zero, sub_zero] at h8
  have h9 : wt a (x 0) + ∑ i ∈ Finset.range n, (wt a (x (i + 1)) - wt a (x i)) * (1 - x i) ≤ 16 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := h8.trans (wt_le a le_rfl)
    linarith
  linarith

section Test
variable {D : Ω → Ev r}

/-- The displacement in the direction of a facet. -/
def along (u : Ev r) (D : Ω → Ev r) (ω : Ω) : Ev r := -act (rank u) (D ω)

theorem along_L (u : Ev r) (hD : MemLp D 2 μ) : MemLp (along u D) 2 μ := by
  have h : MemLp (-fun ω => act (rank u) (D ω)) 2 μ := (MemLp.act' hD (rank u)).neg
  exact h

/-- The dates of a grid. -/
def date (n i : ℕ) : ℝ := ((min i n : ℕ) : ℝ) / n

theorem date_mem {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 ≤ date n i ∧ date n i ≤ 1 := frac_mem hn (min_le_right i n)
theorem date_mono (n : ℕ) : Monotone (date n) := fun _ _ h => frac_mono n (min_le_min_right n h)
theorem date_of {n i : ℕ} (h : i ≤ n) : date n i = (i:ℝ) / n := by rw [date, min_eq_left h]

/-- The predictors of a displacement and of the violations on a grid. -/
def panel (hC : C.S 0 = 0) {l j : Fin (r + 1)} (hj : j ≠ l) {a : ℝ} (ha : 0 ≤ a) (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) :
    Rare.Grid (Lp (Ev r) 2 μ) (((r:ℝ) + 1)⁻¹ * tail a) where
  w i := wt a (seen C (face Δ l j) (date n (i - 1)))
  X i := Nat.casesOn i 0 fun i => pred (Y.F.le (date n i)) (along_L (face Δ l j) hD)
  Y i := Nat.casesOn i 0 fun i => pred (Y.F.le (date n i)) (bad_L Δ Y hj a)
  startX := rfl
  startY := rfl
  pos _ := wt_pos _ _
  ordered i i' h := wt_mono a (seen_mono C _ (date_mem hn _).1 (date_mono n (Nat.sub_le_sub_right h 1)) (date_mem hn _).2)
  small i := by
    refine wt_le a ?_
    rw [← seen_one C (face_norm Δ hj)]
    exact seen_mono C _ (date_mem hn _).1 (date_mem hn _).2 le_rfl
  moment i := by
    cases i with
    | zero =>
      show ‖(0 : Lp (Ev r) 2 μ)‖ ^ 2 ≤ _
      rw [norm_zero, zero_pow two_ne_zero]
      have := tail_nonneg a
      positivity
    | succ i => exact bad_energy Δ Y hC hj ha (date_mem hn i).1 (date_mem hn i).2
  nonlinear i := by
    cases i with
    | zero => exact inner_zero_left _
    | succ i => exact pred_cross (Y.F.le _) (Y.F.le _) (Y.F.mono (date_mono n (Nat.le_succ i))) _ _
  cross i := by
    cases i with
    | zero => exact inner_zero_left _
    | succ i => exact pred_cross (Y.F.le _) (Y.F.le _) (Y.F.mono (date_mono n (Nat.le_succ i))) _ _
  cross' i := by
    cases i with
    | zero => exact inner_zero_right _
    | succ i => rw [real_inner_comm]; exact pred_cross (Y.F.le _) (Y.F.le _) (Y.F.mono (date_mono n (Nat.le_succ i))) _ _

/-- The weighted energy of the predictors is at most the cost on the grid. -/
theorem panel_cost (hC : C.S 0 = 0) {l j : Fin (r + 1)} (hj : j ≠ l) {a : ℝ} (ha : 0 ≤ a) (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    (panel Δ Y hC hj ha hD hn).primal (n + 1) ≤ Y.grid (lone C (face Δ l j) a hε) D n := by
  have hu := face_norm Δ hj
  set u := face Δ l j with hud
  have hA := along_L u hD
  let e (i : ℕ) : ℝ := Nat.casesOn i (‖hA.toLp _‖ ^ 2) fun i => ‖hA.toLp _ - pred (Y.F.le (date n i)) hA‖ ^ 2
  have h1 : (panel Δ Y hC hj ha hD hn).primal (n + 1) = ∑ i ∈ Finset.range (n + 1), wt a (seen C u (date n i)) * (e i - e (i + 1)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i with
    | zero =>
      show wt a (seen C u (date n 0)) * ‖pred (Y.F.le (date n 0)) hA - 0‖ ^ 2 = _
      rw [sub_zero, pred_first]; rfl
    | succ i =>
      show wt a (seen C u (date n (i + 1))) * ‖pred (Y.F.le (date n (i + 1))) hA - pred (Y.F.le (date n i)) hA‖ ^ 2 = _
      rw [pred_step (Y.F.le _) (Y.F.le _) (Y.F.mono (date_mono n (Nat.le_succ i)))]
  have hK (s : ℝ) : (lone C u a hε).K s = wt a (seen C u s) • rank u + ε • 1 := rfl
  have he (i : ℕ) : e (i + 1) = (rank u * Y.res D (date n i)).trace := rank_gap (Y.F.le _) hu hD hA
  have h0 : e 0 = (rank u * second μ D).trace := by
    show ‖hA.toLp _‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, inner_toLp hA hA, rank_second hD]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [along, rank_act, inner_neg_neg, real_inner_self_eq_norm_sq, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs]
  rw [h1, abel, Y.grid_split]
  have h3 : 0 ≤ wt a (seen C u (date n n)) * e (n + 1) := mul_nonneg (wt_pos _ _).le (sq_nonneg _)
  have h4 : wt a (seen C u (date n 0)) * e 0 ≤ ((lone C u a hε).K 0 * second μ D).trace := by
    have hd : date n 0 = 0 := by rw [date_of (Nat.zero_le n)]; simp
    rw [hd, hK, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, h0, smul_eq_mul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hε.le (quad_nonneg hD PosSemidef.one))
  have h5 : ∑ i ∈ Finset.range n, (wt a (seen C u (date n (i + 1))) - wt a (seen C u (date n i))) * e (i + 1) =
      ∑ i ∈ Finset.range n, (((lone C u a hε).K (((i + 1 : ℕ) : ℝ) / n) - (lone C u a hε).K ((i:ℝ) / n)) * Y.res D ((i:ℝ) / n)).trace := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [he, date_of hi'.le, date_of (Nat.succ_le_of_lt hi'), hK, hK, add_sub_add_right_eq_sub, ← sub_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith

/-- **Every displacement that meets the margin is correlated with the violations.** -/
theorem bad_corr (hC : C.S 0 = 0) {l j : Fin (r + 1)} (hj : j ≠ l) (a : ℝ) (hD : Meets Y Δ (-(Real.sqrt 2 * a)) D) :
    ((r:ℝ) + 1)⁻¹ * excess a ≤ ∫ ω, ⟪along (face Δ l j) D ω, bad Δ Y l j a ω⟫ ∂μ := by
  have hu := face_norm Δ hj
  set u := face Δ l j with hud
  let f (x : ℝ) : ℝ := (Ioi a).indicator (fun x => x - a) x
  have hf : Measurable f := (by fun_prop : Measurable fun x : ℝ => x - a).indicator measurableSet_Ioi
  have hfi : Integrable f (gaussianReal 0 1) := by
    have := power_int a 1
    simp only [pow_one] at this
    exact this.indicator measurableSet_Ioi
  have hL := score_law hu
  have hc : Measurable fun z : Ev r => ⟪u, z⟫ := by fun_prop
  have hint : Integrable (fun z => f ⟪u, z⟫) (stdGaussian (Ev r)) := by rw [← hL] at hfi; exact hfi.comp_measurable hc
  have hval : ∫ z, f ⟪u, z⟫ ∂(stdGaussian (Ev r)) = excess a := by
    rw [excess, ← integral_indicator measurableSet_Ioi, ← hL, integral_map hc.aemeasurable hf.aestronglyMeasurable]
  let F (i : Fin (r + 1)) (z : Ev r) : ℝ := if i = l then f ⟪u, z⟫ else 0
  have hFm (i : Fin (r + 1)) : Measurable (F i) := by
    unfold F; split_ifs
    · exact hf.comp hc
    · exact measurable_const
  have hFi (i : Fin (r + 1)) : Integrable (F i) (stdGaussian (Ev r)) := by
    unfold F; split_ifs
    · exact hint
    · exact integrable_zero _ _ _
  have hS := past_psd (C := C) hC le_rfl zero_le_one
  have hQ := next_psd (C := C) le_rfl zero_le_one
  have hsum := sum_law hS hQ (add_sub_cancel _ _)
  have hsm : Measurable fun p : Ev r × Ev r => p.1 + p.2 := by fun_prop
  have h1 := mean_parts Y hC le_rfl zero_le_one (f := fun i p => F i (p.1 + p.2)) (fun i => (hFm i).comp hsm) fun i => by
    have := hFi i
    rw [← hsum] at this
    exact this.comp_measurable hsm
  have h2 (i : Fin (r + 1)) : ∫ p : Ev r × Ev r, F i (p.1 + p.2) ∂((gau (C.S 0)).prod (gau (1 - C.S 0))) = if i = l then excess a else 0 := by
    have h3 : ∫ p : Ev r × Ev r, F i (p.1 + p.2) ∂((gau (C.S 0)).prod (gau (1 - C.S 0))) = ∫ z, F i z ∂(stdGaussian (Ev r)) := by
      rw [← hsum, integral_map hsm.aemeasurable (hFm i).aestronglyMeasurable]
    rw [h3]; unfold F; split_ifs
    · exact hval
    · simp
  obtain ⟨h3, h4⟩ := h1
  simp_rw [h2] at h4
  rw [Finset.sum_ite_eq' _ l, if_pos (Finset.mem_univ l)] at h4
  rw [← h4]
  refine integral_mono_ae h3 (ip_int (along_L u hD.2.1) (bad_L Δ Y hj a)) ?_
  filter_upwards [hD.2.2] with ω hω
  simp only [Pi.sub_apply, add_sub_cancel, F, f, bad, viol, along]
  split_ifs with hl
  · by_cases hx : a < ⟪u, Y.B 1 ω⟫
    · rw [indicator_of_mem (show ⟪u, Y.B 1 ω⟫ ∈ Ioi a from hx), indicator_of_mem (show Y.B 1 ω ∈ {z : Ev r | a < ⟪u, z⟫} from hx)]
      rw [hl] at hω
      have h5 := hω j hj
      rw [face_dir, neg_le_neg_iff, ← hud] at h5
      have h6 := le_of_mul_le_mul_left h5 (by positivity : 0 < Real.sqrt 2)
      rw [inner_add_right] at h6
      rw [rank_act, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; linarith
    · rw [indicator_of_notMem (show ⟪u, Y.B 1 ω⟫ ∉ Ioi a from hx), indicator_of_notMem (show Y.B 1 ω ∉ {z : Ev r | a < ⟪u, z⟫} from hx), inner_zero_right]
  · rw [inner_zero_right]

/-- **The cost of one competitor.** -/
theorem lone_cost (hC : C.S 0 = 0) {l j : Fin (r + 1)} (hj : j ≠ l) {a : ℝ} (ha : 1 ≤ a) (hD : Meets Y Δ (-(Real.sqrt 2 * a)) D) {ε : ℝ} (hε : 0 < ε) :
    (3⁻¹:ℝ) ^ 2 * (((r:ℝ) + 1)⁻¹ * tail a) / (2 * a ^ 2) ≤ Y.cost (lone C (face Δ l j) a hε) D := by
  have ha0 : 0 < a := by linarith
  refine le_ciInf fun n => ?_
  refine le_trans ?_ (panel_cost Δ Y hC hj ha0.le hD.2.1 (Nat.succ_pos n) hε)
  refine Rare.Grid.obstruction _ _ (mul_nonneg (by positivity) (tail_nonneg a)) (by norm_num) ha0 ?_
  have hA := along_L (face Δ l j) hD.2.1
  have hB := bad_L Δ Y hj a
  have hd : date (n + 1) (n + 1) = 1 := by rw [date_of le_rfl, frac_last (Nat.succ_pos n)]
  have hAm : AEStronglyMeasurable[Y.F (date (n + 1) (n + 1))] (along (face Δ l j) D) μ := by
    rw [hd]
    have h1 : Measurable[Y.F 1] (along (face Δ l j) D) := ((act (rank (face Δ l j))).continuous.measurable.comp hD.1).neg
    exact h1.stronglyMeasurable.aestronglyMeasurable
  have hBm : AEStronglyMeasurable[Y.F (date (n + 1) (n + 1))] (bad Δ Y l j a) μ := by
    rw [hd]; exact (bad_told Δ Y l j a).stronglyMeasurable.aestronglyMeasurable
  show _ ≤ ⟪pred (Y.F.le (date (n + 1) (n + 1))) hA, pred (Y.F.le (date (n + 1) (n + 1))) hB⟫
  rw [pred_known _ hA hAm, pred_known _ hB hBm, inner_toLp hA hB]
  refine le_trans ?_ (bad_corr Δ Y hC hj a hD)
  have h1 := tail_le_excess ha
  have h2 : 3⁻¹ * tail a / a ≤ excess a := by rw [div_le_iff₀ ha0]; linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  refine le_trans (le_of_eq ?_) h3
  ring
end Test

/-- **Theorem 2, restricted threshold, from below.** -/
theorem res_ge_tail (hr : 0 < r) (Z : Paths r) {a : ℝ} (ha : 1 ≤ a) : tail a / (306 * ((r:ℝ) + 1)) ≤ deltaRes Δ hr Z (-(Real.sqrt 2 * a)) := by
  have ha0 : 0 < a := by linarith
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hp := tail_nonneg a
  obtain ⟨j, hj⟩ := other hr 0
  have hε : 0 < 1 / (r * a ^ 2) := by positivity
  have main : Real.sqrt (tail a / (306 * ((r:ℝ) + 1))) ≤ (resGame Δ hr Z).root (-(Real.sqrt 2 * a)) := by
    refine le_ciInf fun C => ?_
    refine le_trans ?_ ((resGame Δ hr Z).below C (lone C.1 (face Δ 0 j) a hε) _)
    show _ ≤ (trial (Z.flow C) (lone C.1 (face Δ 0 j) a hε) Δ hr).price _
    refine le_csInf ((trial (Z.flow C) (lone C.1 (face Δ 0 j) a hε) Δ hr).feasible _) ?_
    rintro _ ⟨D, hD, rfl⟩
    have hV := budget_pos (C := C.1) (lone C.1 (face Δ 0 j) a hε) hr
    rw [size, ← Real.sqrt_div ((Z.flow C).cost_nonneg _ hD.2.1)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hV]
    refine le_trans ?_ (lone_cost Δ (Z.flow C) C.2 hj ha hD hε)
    have h1 := lone_budget C.2 (face_norm Δ hj) ha0 hε
    have h2 : 16 / a ^ 2 + r * (1 / (r * a ^ 2)) = 17 / a ^ 2 := by field_simp; norm_num
    rw [h2] at h1
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) main 2
  rwa [Real.sq_sqrt (by positivity)] at h4
end Multi
#print axioms Multi.res_ge_tail
