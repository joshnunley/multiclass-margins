import Reopt
import Zero
/-! **The unrestricted threshold is larger than the mean squared distance at every negative margin.**
The price grows only on a short last interval. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

theorem act_one (x : Ev r) : act (1 : Mt r) x = x := by simp [act]

/-- A schedule whose price grows from one to two on a last interval of length `τ`. -/
def last (r : ℕ) (τ : ℝ) (h0 : 0 < τ) (h1 : τ ≤ 1) : Sched r where
  m := 2
  a j := if j = 0 then (1 - τ) • 1 else τ • 1
  lam j := if j = 0 then 0 else (2 * τ)⁻¹
  final := (2⁻¹ : ℝ) • 1
  psd j := by
    split_ifs
    · exact PosSemidef.one.smul (sub_nonneg.mpr h1)
    · exact PosSemidef.one.smul h0.le
  sum := by simp [Finset.sum_range_succ, ← add_smul]
  nonneg j := by split_ifs <;> positivity
  mono i j h := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · exact le_rfl
      · simp only [if_true, hj.ne', if_false]; positivity
    · simp only [hi.ne', (hi.trans_le h).ne', if_false]; exact le_rfl
  pos := PosDef.one.smul (by norm_num)

variable {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1)

theorem last_inv {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : (last r τ h0 h1).inv t = ((3 - t) / 2) • 1 := by
  have e : part (t - 1) = t - 1 := part_of_mem (by linarith) (by linarith)
  simp only [Sched.inv, last, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, if_true, Nat.cast_one, one_ne_zero, if_false, e,
    zero_mul, zero_smul, zero_add, smul_smul, ← add_smul]
  congr 1; field_simp; ring

theorem last_inv_zero : (last r τ h0 h1).inv 0 = 1 := by
  have e : part ((0:ℝ) - 1) = 0 := part_of_le (by norm_num)
  simp only [Sched.inv, last, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, if_true, Nat.cast_one, one_ne_zero, if_false, e,
    zero_mul, zero_smul, zero_add, smul_smul, ← add_smul]
  rw [show (2⁻¹ : ℝ) + (2 * τ)⁻¹ * (1 - 0) * τ = 1 by field_simp; ring, one_smul]

theorem last_price {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : (last r τ h0 h1).price t = (2 / (3 - t)) • 1 := by
  rw [Sched.price, last_inv h0 h1 ht1 ht2]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have : 3 - t ≠ 0 := by linarith
  rw [show 2 / (3 - t) * ((3 - t) / 2) = 1 by field_simp, one_smul]

theorem last_cov {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : 1 - (last r τ h0 h1).cov t = (τ * (2 - t)) • 1 := by
  have e : part (t - 1) = t - 1 := part_of_mem (by linarith) (by linarith)
  have e0 : part (t - 0) = 1 := part_of_ge (by linarith)
  simp only [Sched.cov, last, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, if_true, Nat.cast_one, Nat.cast_zero, one_ne_zero, if_false, e, e0,
    zero_add, smul_smul, ← add_smul]
  rw [← one_smul ℝ (1 : Mt r), smul_smul, mul_one, smul_smul, mul_one, ← sub_smul]
  congr 1; ring

/-- The growth of the price. -/
def grow (t : ℝ) : ℝ := 2 / (3 - t) ^ 2

theorem grow_int : IntervalIntegrable grow volume 1 2 ∧ ∫ t in (1:ℝ)..2, grow t = 1 := by
  have hd : ∀ t ∈ uIcc (1:ℝ) 2, HasDerivAt (fun t : ℝ => 2 / (3 - t)) (grow t) t := by
    intro t ht
    rw [uIcc_of_le one_le_two] at ht
    have h : 3 - t ≠ 0 := by linarith [ht.2]
    have := (hasDerivAt_const t (2:ℝ)).div ((hasDerivAt_const t (3:ℝ)).sub (hasDerivAt_id t)) h
    convert! this using 1
    simp only [grow, id, Pi.sub_apply]; ring
  have hc : ContinuousOn grow (uIcc 1 2) := by
    rw [uIcc_of_le one_le_two]
    refine continuousOn_const.div (by fun_prop) fun t ht => ?_
    have : 0 < 3 - t := by linarith [ht.2]
    positivity
  refine ⟨hc.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]; norm_num

theorem grow_ge {t : ℝ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2) : 1 / 2 ≤ grow t := by
  have : 0 < 3 - t := by linarith
  rw [grow, le_div_iff₀ (by positivity)]; nlinarith

/-- The weight of the residual in the budget. -/
def mass : ℝ := ∫ t in (1:ℝ)..2, grow t * (2 - t)

theorem mass_int : IntervalIntegrable (fun t => grow t * (2 - t)) volume 1 2 :=
  grow_int.1.mul_continuousOn (by fun_prop)

theorem mass_le : mass ≤ 1 := by
  rw [← grow_int.2]
  refine intervalIntegral.integral_mono_on one_le_two mass_int grow_int.1 fun t ht => ?_
  exact mul_le_of_le_one_right (by linarith [grow_ge ht.1 ht.2]) (by linarith [ht.1])

theorem mass_ge : 1 / 4 ≤ mass := by
  have h : ∫ t in (1:ℝ)..2, 1 / 2 * (2 - t) = 1 / 4 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (by simp) (by simp)]; norm_num
  rw [← h]
  refine intervalIntegral.integral_mono_on one_le_two ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable _ _) mass_int fun t ht => ?_
  exact mul_le_mul_of_nonneg_right (grow_ge ht.1 ht.2) (by linarith [ht.2])

section System
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : System (last r τ h0 h1) (coin r) μ)

theorem trace_norm {X : Ω → Ev r} (hX : MemLp X 2 μ) : (second μ X).trace = ∫ ω, ‖X ω‖ ^ 2 ∂μ := by
  have h := trace_second hX 1
  rw [Matrix.one_mul] at h
  rw [h]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [act_one, real_inner_self_eq_norm_sq])

/-- The mean square of what is not predicted. -/
def miss (D : Ω → Ev r) (t : ℝ) : ℝ := ∫ ω, ‖(D - μ[D | Y.F t]) ω‖ ^ 2 ∂μ

theorem last_cost {D : Ω → Ev r} (hD : MemLp D 2 μ) : IntervalIntegrable (fun t => grow t * miss h0 h1 Y D t) volume 1 2 ∧
    Y.cost D = ∫ ω, ‖D ω‖ ^ 2 ∂μ + ∫ t in (1:ℝ)..2, grow t * miss h0 h1 Y D t := by
  have e : EqOn (fun t => (last r τ h0 h1).lam 1 * ((last r τ h0 h1).rate 1 t * Y.res D t).trace) (fun t => grow t * miss h0 h1 Y D t) (uIcc 1 2) := by
    intro t ht
    rw [uIcc_of_le one_le_two] at ht
    have h3 : 3 - t ≠ 0 := by linarith [ht.2]
    have hr : Y.res D t = second μ (D - μ[D | Y.F t]) := rfl
    have ha : (last r τ h0 h1).a 1 = τ • 1 := by simp [last]
    have hl : (last r τ h0 h1).lam 1 = (2 * τ)⁻¹ := by simp [last]
    simp only
    rw [Sched.rate, last_price h0 h1 ht.1 ht.2, ha, hl]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
    rw [hr, trace_norm (res_memLp (Y.F.le t) hD), miss, grow]
    field_simp
  have hi := Y.rate_int hD 1 1 2
  refine ⟨hi.congr fun t ht => e (uIoc_subset_uIcc ht), ?_⟩
  rw [← intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul]
  have hp : (last r τ h0 h1).price 0 = 1 := by rw [Sched.price, last_inv_zero, inv_one]
  have hl0 : (last r τ h0 h1).lam 0 = 0 := by simp [last]
  have hm : (last r τ h0 h1).m = 2 := rfl
  rw [System.cost, hp, Matrix.one_mul, trace_norm hD, hm, Finset.sum_range_succ, Finset.sum_range_one, hl0, zero_mul, zero_add]
  norm_num [Sched.rate]

theorem flow_field (s : ℝ) : Y.flow.F s = Y.F (2 * s) := rfl

include Y in
theorem last_budget : budget (last r τ h0 h1).clock (last r τ h0 h1).rated = r + r * τ * mass := by
  have hB : MemLp (Y.flow.B 1) 2 μ := B_L Y.flow
  rw [budget_eq Y.flow, Y.flow_cost two_pos hB, (last_cost h0 h1 Y hB).2]
  have a1 : ∫ ω, ‖Y.flow.B 1 ω‖ ^ 2 ∂μ = r := by rw [← trace_norm hB, second_last, Matrix.trace_one, Fintype.card_fin]
  rw [a1, mass, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le one_le_two] at ht
  have a2 := res_last Y.flow (s := t / 2) (by linarith [ht.1]) (by linarith [ht.2])
  have a3 : (last r τ h0 h1).clock.S (t / 2) = (last r τ h0 h1).cov t := by
    show (last r τ h0 h1).cov (((2:ℕ):ℝ) * (t / 2)) = _
    congr 1; push_cast; ring
  have a4 : Y.flow.F (t / 2) = Y.F t := by rw [flow_field]; congr 1; ring
  rw [Flow.res, a3, a4, last_cov h0 h1 ht.1 ht.2] at a2
  have a5 : miss h0 h1 Y (Y.flow.B 1) t = r * (τ * (2 - t)) := by
    rw [miss, ← trace_norm (res_memLp (Y.F.le t) hB), a2, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  simp only
  rw [a5]; ring

variable (Δ : Simplex r)

theorem corrAt_scalar (hr : 0 < r) (t q : ℝ) : corrAt Δ t (q • 1) = q * (r * corr Δ t) := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [corr, mul_inv_cancel_left₀ hr', corrAt]
  simp_rw [act_smul, act_one, real_inner_smul_right, integral_const_mul, ← mul_neg, ← Finset.mul_sum]
  ring

/-- **The cost on the last schedule.** -/
theorem last_low (hr : 0 < r) (hq : r * τ ≤ 1 / 2) {t : ℝ} (hb : 3 * bend r * Real.sqrt (r * τ) ≤ corr Δ t - base Δ t)
    {D : Ω → Ev r} (hD : Meets Y.flow Δ t D) :
    base Δ t * budget (last r τ h0 h1).clock (last r τ h0 h1).rated + r * τ * ((corr Δ t - base Δ t) / 2) * mass ≤ Y.flow.cost (last r τ h0 h1).rated D := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hL := hD.2.1
  obtain ⟨c1, c2⟩ := last_cost h0 h1 Y hL
  set N := ∫ ω, ‖D ω‖ ^ 2 ∂μ
  rw [Y.flow_cost two_pos hL, c2, last_budget h0 h1 Y]
  have hN : N = ∫ s in (1:ℝ)..2, grow s * N := by rw [intervalIntegral.integral_mul_const, grow_int.2, one_mul]
  have hi1 : IntervalIntegrable (fun s => grow s * N) volume 1 2 := grow_int.1.mul_const N
  have hsum : N + ∫ s in (1:ℝ)..2, grow s * miss h0 h1 Y D s = ∫ s in (1:ℝ)..2, (grow s * N + grow s * miss h0 h1 Y D s) := by
    rw [intervalIntegral.integral_add hi1 c1, ← hN]
  rw [hsum]
  have hi2 : IntervalIntegrable (fun s => grow s * (r * base Δ t)) volume 1 2 := grow_int.1.mul_const _
  have hi3 : IntervalIntegrable (fun s => r * τ * (base Δ t + (corr Δ t - base Δ t) / 2) * (grow s * (2 - s))) volume 1 2 := mass_int.const_mul _
  have hl : base Δ t * (r + r * τ * mass) + r * τ * ((corr Δ t - base Δ t) / 2) * mass =
      ∫ s in (1:ℝ)..2, (grow s * (r * base Δ t) + r * τ * (base Δ t + (corr Δ t - base Δ t) / 2) * (grow s * (2 - s))) := by
    rw [intervalIntegral.integral_add hi2 hi3, intervalIntegral.integral_mul_const, grow_int.2, intervalIntegral.integral_const_mul, ← mass]; ring
  rw [hl]
  refine intervalIntegral.integral_mono_on one_le_two (hi2.add hi3) (hi1.add c1) fun s hs => ?_
  have hg : 0 < grow s := by linarith [grow_ge hs.1 hs.2]
  have a3 : (last r τ h0 h1).clock.S (s / 2) = (last r τ h0 h1).cov s := by
    show (last r τ h0 h1).cov (((2:ℕ):ℝ) * (s / 2)) = _
    congr 1; push_cast; ring
  have a4 : Y.flow.F (s / 2) = Y.F s := by rw [flow_field]; congr 1; ring
  have hcov := last_cov (r := r) h0 h1 hs.1 hs.2
  have htr : (1 - (last r τ h0 h1).clock.S (s / 2)).trace = r * τ * (2 - s) := by
    rw [a3, hcov, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; ring
  have hx0 : 0 ≤ 2 - s := by linarith [hs.2]
  have hx1 : 2 - s ≤ 1 := by linarith [hs.1]
  have hrt : 0 < r * τ := mul_pos hr' h0
  have hd := date_low Δ Y.flow (clock_zero _) (s := s / 2) (by linarith [hs.1]) (by linarith [hs.2])
    (by rw [htr]; nlinarith) zero_le_one le_rfl hr hD
  rw [a4] at hd
  have hm : ∫ ω, ‖(D - μ[D | Y.F s]) ω‖ ^ 2 ∂μ = miss h0 h1 Y D s := rfl
  rw [hm, loss, htr] at hd
  have a5 : corrAt Δ t (1 - (last r τ h0 h1).clock.S (s / 2)) = r * τ * (2 - s) * corr Δ t := by rw [a3, hcov, corrAt_scalar Δ hr]; ring
  rw [a5] at hd
  have hsq : Real.sqrt (r * τ * (2 - s)) ≤ Real.sqrt (r * τ) := Real.sqrt_le_sqrt (mul_le_of_le_one_right hrt.le hx1)
  have hbn := bend_nonneg r
  have hk : 3 * bend r * Real.sqrt (r * τ * (2 - s)) ≤ corr Δ t - base Δ t := (mul_le_mul_of_nonneg_left hsq (by positivity)).trans hb
  have hk2 := mul_le_mul_of_nonneg_left hk (mul_nonneg hrt.le hx0)
  have key : r * base Δ t + r * τ * (base Δ t + (corr Δ t - base Δ t) / 2) * (2 - s) ≤ N + miss h0 h1 Y D s := by nlinarith
  have := mul_le_mul_of_nonneg_left key hg.le
  calc _ = grow s * (r * base Δ t + r * τ * (base Δ t + (corr Δ t - base Δ t) / 2) * (2 - s)) := by ring
    _ ≤ _ := this
    _ = _ := by ring

theorem last_trial (hr : 0 < r) (hq : r * τ ≤ 1 / 2) {t : ℝ} (hb : 3 * bend r * Real.sqrt (r * τ) ≤ corr Δ t - base Δ t) :
    Real.sqrt (base Δ t + τ * (corr Δ t - base Δ t) / 16) ≤ (trial Y.flow (last r τ h0 h1).rated Δ hr).price t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hV := budget_pos (C := (last r τ h0 h1).clock) (last r τ h0 h1).rated hr
  have hd : 0 ≤ corr Δ t - base Δ t := le_trans (by have := bend_nonneg r; positivity) hb
  refine le_csInf ((trial Y.flow (last r τ h0 h1).rated Δ hr).feasible t) ?_
  rintro _ ⟨D, hD, rfl⟩
  have h := last_low h0 h1 Y Δ hr hq hb hD
  rw [size, ← Real.sqrt_div (Y.flow.cost_nonneg _ hD.2.1)]
  refine Real.sqrt_le_sqrt ?_
  rw [le_div_iff₀ hV]
  refine le_trans ?_ h
  rw [add_mul]
  refine add_le_add le_rfl ?_
  rw [last_budget h0 h1 Y]
  have h2 : (r:ℝ) + r * τ * mass ≤ 2 * r := by
    have : τ * mass ≤ 1 := mul_le_one₀ h1 (by linarith [mass_ge]) mass_le
    nlinarith
  have h3 : 0 ≤ τ * (corr Δ t - base Δ t) / 16 := by positivity
  calc _ ≤ τ * (corr Δ t - base Δ t) / 16 * (2 * r) := mul_le_mul_of_nonneg_left h2 h3
    _ = r * τ * ((corr Δ t - base Δ t) / 2) * (1 / 4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left mass_ge (by positivity)
end System

section Bounds
variable (Δ : Simplex r)

theorem near_mono (t : ℝ) (l : Fin (r + 1)) (z w : Ev r) : 0 ≤ ⟪Δ.near t l z - Δ.near t l w, z - w⟫ := by
  have h := (Δ.nearest t l).pair z w
  rw [Δ.nearest_R, Δ.nearest_R] at h
  have h' : ⟪Δ.push t l z - Δ.push t l w, Δ.near t l z - Δ.near t l w⟫ ≤ 0 := h
  have e : z - w = (Δ.near t l z - Δ.near t l w) - (Δ.push t l z - Δ.push t l w) := by simp only [Simplex.near]; abel
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
  have := sq_nonneg ‖Δ.near t l z - Δ.near t l w‖
  linarith

theorem corr_le (hr : 0 < r) (t : ℝ) : corr Δ t ≤ 1 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h (l : Fin (r + 1)) : -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)) ≤ r := by
    have i0 : Integrable (fun z : Ev r => ‖z‖ ^ 2) (stdGaussian (Ev r)) := norm_pow_int 2
    have i1 := push_corr_int Δ t l
    have i2 : Integrable (fun z : Ev r => ⟪Δ.near t l 0, z⟫) (stdGaussian (Ev r)) := id_int.const_inner _
    have h2 : ∫ z : Ev r, ⟪Δ.near t l 0, z⟫ ∂(stdGaussian (Ev r)) ≤ ∫ z : Ev r, (‖z‖ ^ 2 + ⟪Δ.push t l z, z⟫) ∂(stdGaussian (Ev r)) := by
      refine integral_mono i2 (i0.add i1) fun z => ?_
      have := near_mono Δ t l z 0
      rw [sub_zero, inner_sub_left] at this
      have e : ⟪Δ.near t l z, z⟫ = ‖z‖ ^ 2 + ⟪Δ.push t l z, z⟫ := by rw [Simplex.near, inner_add_left, real_inner_self_eq_norm_sq]
      simp only; linarith
    have h3 : ∫ z : Ev r, ‖z‖ ^ 2 ∂(stdGaussian (Ev r)) = r := by
      have a1 := trace_norm (μ := gau (1 : Mt r)) (X := fun x : Ev r => x) (gau_L 1)
      rw [second_gau PosSemidef.one, Matrix.trace_one, Fintype.card_fin, gau_one] at a1
      exact a1.symm
    rw [inner_mean, integral_add i0 i1, h3] at h2
    linarith
  rw [corr, inv_mul_le_iff₀ hr', mul_one]
  exact mean_le h

theorem raise_pos (hr : 0 < r) (t : ℝ) : 0 < raise Δ t := by
  refine (raise_nonneg Δ t).lt_of_ne' fun h => (base_pos Δ hr t).ne' ?_
  have hr0 : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr' : (r:ℝ)⁻¹ ≠ 0 := inv_ne_zero hr0
  have hr2 : ((r:ℝ) + 1)⁻¹ ≠ 0 := by positivity
  rw [raise, mul_eq_zero, or_iff_right hr', mul_eq_zero, or_iff_right hr2,
    Finset.sum_eq_zero_iff_of_nonneg fun l _ => integral_nonneg fun z => Δ.lift_nonneg z] at h
  rw [base_eq, Finset.sum_eq_zero, mul_zero, mul_zero]
  intro l hl
  have h2 := (integral_eq_zero_iff_of_nonneg (fun z => Δ.lift_nonneg z) (lift_int Δ t l)).mp (h l hl)
  refine integral_eq_zero_of_ae (h2.mono fun z hz => ?_)
  have h3 : Δ.lift t l z = 0 := hz
  have h4 : Δ.push t l z = 0 := by
    have h5 := Δ.mul_sum (t := t) (l := l) z
    rw [h3, Finset.sum_eq_zero_iff_of_nonneg fun j _ => Δ.mul_nonneg z j] at h5
    exact Finset.sum_eq_zero fun j hj => by rw [h5 j hj, zero_smul]
  simp only [h4, norm_zero, Pi.zero_apply]; norm_num

theorem lift_drop {t : ℝ} (ht : t ≤ 0) (l : Fin (r + 1)) (z : Ev r) : Δ.lift 0 l z + t ≤ Δ.lift t l z := by
  refine Δ.le_lift ?_
  have e : Δ.bal t l z (Δ.lift 0 l z + t) = Δ.lift 0 l z := by
    conv_rhs => rw [← Δ.lift_eq z]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [Simplex.gap]; ring
  rw [e]; linarith

theorem raise_drop (hr : 0 < r) {t : ℝ} (ht : t ≤ 0) : raise Δ 0 + t ≤ raise Δ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h (l : Fin (r + 1)) : ∫ z, Δ.lift 0 l z ∂(stdGaussian (Ev r)) + t ≤ ∫ z, Δ.lift t l z ∂(stdGaussian (Ev r)) := by
    have h2 := integral_mono ((lift_int Δ 0 l).add (integrable_const t)) (lift_int Δ t l) (lift_drop Δ ht l)
    have h3 := integral_add (lift_int Δ 0 l) (integrable_const (μ := stdGaussian (Ev r)) t)
    simp only [Pi.add_apply] at h2 h3
    rw [h3, integral_const, probReal_univ, one_smul] at h2
    exact h2
  have h4 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => h l
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  push_cast at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (r:ℝ)⁻¹ * ((r:ℝ) + 1)⁻¹)
  have h6 : t ≤ (r:ℝ)⁻¹ * t := by
    have : (r:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
    nlinarith
  have h7 : (r:ℝ)⁻¹ * ((r:ℝ) + 1)⁻¹ * (((r:ℝ) + 1) * t) = (r:ℝ)⁻¹ * t := by field_simp
  rw [raise, raise]
  rw [mul_add, h7] at h5
  linarith [mul_assoc (r:ℝ)⁻¹ ((r:ℝ) + 1)⁻¹ (∑ l, ∫ z, Δ.lift 0 l z ∂(stdGaussian (Ev r))),
    mul_assoc (r:ℝ)⁻¹ ((r:ℝ) + 1)⁻¹ (∑ l, ∫ z, Δ.lift t l z ∂(stdGaussian (Ev r)))]

variable (hr : 0 < r) (W : Systems r (coin r))

/-- The constant of the lower bound. -/
def lowC (r : ℕ) : ℝ := (r * (2 + 9 * bend r ^ 2))⁻¹ / 16

include hr in
theorem lowC_pos : 0 < lowC r := by have : (0:ℝ) < r := by exact_mod_cast hr
                                    unfold lowC; positivity

/-- **The lower bound at negative margins**, in terms of the two constants. -/
theorem all_ge_cube {t : ℝ} (ht : t < 0) : base Δ t + lowC r * (corr Δ t - base Δ t) ^ 3 ≤ deltaAll Δ hr W t := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  set d := corr Δ t - base Δ t with hd
  have hd0 : 0 < d := by have := mul_pos (neg_pos.mpr ht) (raise_pos Δ hr t); rw [hd, base_corr]; linarith
  have hd1 : d ≤ 1 := by linarith [corr_le Δ hr t, base_pos Δ hr t]
  set b := bend r with hb
  have hb0 : 0 ≤ b := bend_nonneg r
  let τ := (r * (2 + 9 * b ^ 2))⁻¹ * d ^ 2
  have hden : 0 < 2 + 9 * b ^ 2 := by positivity
  have hrτ : r * τ = d ^ 2 / (2 + 9 * b ^ 2) := by simp only [τ]; field_simp
  have hτ0 : 0 < τ := by positivity
  have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0.le hd1
  have hq : r * τ ≤ 1 / 2 := by rw [hrτ, div_le_iff₀ hden]; nlinarith [sq_nonneg b]
  have hτ1 : τ ≤ 1 := by nlinarith
  have hbe : 3 * b * Real.sqrt (r * τ) ≤ d := by
    refine le_of_sq_le_sq ?_ hd0.le
    rw [mul_pow, Real.sq_sqrt (by positivity), hrτ, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [sq_nonneg b, sq_nonneg d]
  have h2 := last_trial hτ0 hτ1 (W.sys (last r τ hτ0 hτ1)) Δ hr hq hbe
  have h3 : (trial (W.sys (last r τ hτ0 hτ1)).flow (last r τ hτ0 hτ1).rated Δ hr).price t ≤ (allGame Δ hr W).root t :=
    le_ciInf fun s => (allGame Δ hr W).below s (last r τ hτ0 hτ1) t
  have hp : 0 ≤ base Δ t + τ * d / 16 := add_nonneg (base_pos Δ hr t).le (by positivity)
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h2.trans h3) 2
  rw [Real.sq_sqrt hp] at h4
  refine le_trans (le_of_eq ?_) h4
  simp only [τ, lowC]; ring

/-- **The unrestricted threshold is strictly larger than the mean squared distance at every negative margin.** -/
theorem all_gt_base {t : ℝ} (ht : t < 0) : base Δ t < deltaAll Δ hr W t := by
  have hd0 : 0 < corr Δ t - base Δ t := by have := mul_pos (neg_pos.mpr ht) (raise_pos Δ hr t); rw [base_corr]; linarith
  exact (lt_add_of_pos_right _ (mul_pos (lowC_pos hr) (pow_pos hd0 3))).trans_le (all_ge_cube Δ hr W ht)

/-- **Theorem 1, the cubic lower bound.** -/
theorem all_cubic : ∃ c > 0, ∃ t₀ > 0, ∀ t, -t₀ ≤ t → t < 0 → base Δ t + c * |t| ^ 3 ≤ deltaAll Δ hr W t := by
  have h0 := raise_pos Δ hr 0
  refine ⟨lowC r * (raise Δ 0 / 2) ^ 3, mul_pos (lowC_pos hr) (by positivity), raise Δ 0 / 2, by positivity, fun t h1 h2 => ?_⟩
  refine le_trans (add_le_add le_rfl ?_) (all_ge_cube Δ hr W h2)
  have h3 := raise_drop Δ hr h2.le
  have h4 : raise Δ 0 / 2 * |t| ≤ corr Δ t - base Δ t := by
    rw [base_corr, abs_of_neg h2]
    have : raise Δ 0 / 2 ≤ raise Δ t := by linarith
    nlinarith
  have h5 := pow_le_pow_left₀ (by positivity) h4 3
  calc _ = lowC r * (raise Δ 0 / 2 * |t|) ^ 3 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (lowC_pos hr).le
end Bounds
end Multi
#print axioms Multi.all_ge_cube
#print axioms Multi.all_gt_base
#print axioms Multi.all_cubic
