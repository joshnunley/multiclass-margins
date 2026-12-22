import Glue
import Budget
/-! The price that grows like the inverse of the remaining variance. The cost of every correction
is at least the Gaussian loss of a capped squared distance. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The schedule `s I` with the price `I / (ε + 1 - s)`. -/
def melt (r : ℕ) (ε : ℝ) (hε : 0 < ε) : Sched r where
  m := 1
  a _ := 1
  lam _ := 1
  final := ε • 1
  psd _ := PosSemidef.one
  sum := by simp
  nonneg _ := zero_le_one
  mono := monotone_const
  pos := PosDef.one.smul hε

variable {ε : ℝ} (hε : 0 < ε)

theorem melt_price {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (melt r ε hε).price t = (ε + 1 - t)⁻¹ • 1 := by
  have h : 0 < ε + 1 - t := by linarith
  have e : (melt r ε hε).inv t = (ε + 1 - t) • 1 := by
    simp only [Sched.inv, melt, Finset.sum_range_one, Nat.cast_zero, sub_zero, part_of_mem h0 h1, one_mul]
    rw [← add_smul]; congr 1; ring
  rw [Sched.price, e]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ h.ne', one_smul]

theorem melt_budget : (melt r ε hε).budget = r * Real.log (1 + 1 / ε) := by
  have h (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) : ((melt r ε hε).price t * (melt r ε hε).a 0).trace = r * (ε + 1 - t)⁻¹ := by
    rw [uIcc_of_le zero_le_one] at ht
    have e : (melt r ε hε).a 0 = 1 := rfl
    rw [melt_price hε ht.1 ht.2, e, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hm : (melt r ε hε).m = 1 := rfl
  rw [Sched.budget, hm, Finset.sum_range_one, Nat.cast_zero, zero_add, intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul]
  congr 1
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => -Real.log (ε + 1 - t)) ((ε + 1 - t)⁻¹) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h : ε + 1 - t ≠ 0 := by linarith [ht.2]
    have := (((hasDerivAt_const t (ε + 1)).sub (hasDerivAt_id t)).log h).neg
    convert! this using 1
    simp only [Pi.sub_apply, id]; field_simp; ring
  have hc : ContinuousOn (fun t : ℝ => (ε + 1 - t)⁻¹) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.inv₀ (by fun_prop) fun t ht => by linarith [ht.2]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable, sub_zero, add_sub_cancel_right, sub_neg_eq_add, neg_add_eq_sub,
    ← Real.log_div (by positivity) hε.ne']
  congr 1; field_simp

theorem small_square {x y d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (h : d ≤ x + y) : min 1 (d ^ 2 / 4) ≤ min 1 x + y ^ 2 / 4 := by
  rcases le_total 1 x with h1 | h1
  · rw [min_eq_left h1]; exact (min_le_left _ _).trans (by nlinarith [sq_nonneg y])
  rw [min_eq_right h1]
  rcases le_total d 2 with h2 | h2
  · refine (min_le_right _ _).trans ?_
    rcases le_total d x with h3 | h3
    · nlinarith [sq_nonneg y]
    · have : (d - x) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      nlinarith [mul_nonneg hx (by linarith : 0 ≤ 2 - d), sq_nonneg x]
  · refine (min_le_left _ _).trans ?_
    have : (2 - x) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith [sq_nonneg x]

variable (Δ : Simplex r) (t : ℝ)

/-- The capped squared distance. -/
def dent (l : Fin (r + 1)) (z : Ev r) : ℝ := min 1 (‖Δ.push t l z‖ ^ 2 / 4)
/-- The capped distance. -/
def chip (l : Fin (r + 1)) (z : Ev r) : ℝ := min 1 ‖Δ.push t l z‖

theorem chip_tame {M : ℝ} (hM : 0 ≤ M) (l : Fin (r + 1)) : Projection.Law.Tame M M fun z => -(M * chip Δ t l z) where
  lip x y := by
    have h1 := norm_sub_norm_le (Δ.push t l y) (Δ.push t l x)
    have h2 := (h1.trans (Δ.push_lip y x)).trans_eq (norm_sub_rev y x)
    have h3 : chip Δ t l y ≤ chip Δ t l x + ‖x - y‖ := by
      rw [chip, chip, ← min_add_add_right]
      exact le_min ((min_le_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))) ((min_le_right _ _).trans (by linarith))
    have := mul_le_mul_of_nonneg_left h3 hM
    linarith
  bdd x := by
    have h1 : 0 ≤ chip Δ t l x := le_min zero_le_one (norm_nonneg _)
    rw [abs_neg, abs_of_nonneg (mul_nonneg hM h1)]
    exact mul_le_of_le_one_right hM (min_le_left _ _)

theorem dent_nonneg (l : Fin (r + 1)) (z : Ev r) : 0 ≤ dent Δ t l z := le_min zero_le_one (by positivity)

theorem dent_tame {M : ℝ} (hM : 0 ≤ M) (l : Fin (r + 1)) : Projection.Law.Tame M M fun z => -(M * dent Δ t l z) where
  lip x y := by
    have h1 := norm_sub_norm_le (Δ.push t l y) (Δ.push t l x)
    have h2 := (h1.trans (Δ.push_lip y x)).trans_eq (norm_sub_rev y x)
    have h3 : dent Δ t l y ≤ dent Δ t l x + ‖x - y‖ := by
      have hx := norm_nonneg (Δ.push t l x)
      have hy := norm_nonneg (Δ.push t l y)
      have hn := norm_nonneg (x - y)
      rw [dent, dent, ← min_add_add_right]
      refine le_min ((min_le_left _ _).trans (le_add_of_nonneg_right hn)) ?_
      set p := ‖Δ.push t l x‖
      set q := ‖Δ.push t l y‖
      rcases le_total q p with h | h
      · exact (min_le_right _ _).trans (by nlinarith)
      rcases le_total q 2 with h4 | h4
      · refine (min_le_right _ _).trans ?_
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 4 - (p + q))]
      · refine (min_le_left _ _).trans ?_
        rcases le_total p 2 with h5 | h5
        · nlinarith [mul_nonneg (sub_nonneg.mpr h5) (by linarith : 0 ≤ 2 - p)]
        · nlinarith
    have := mul_le_mul_of_nonneg_left h3 hM
    linarith
  bdd x := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hM (dent_nonneg Δ t l x))]
    exact mul_le_of_le_one_right hM (min_le_left _ _)

theorem soft_int {M : ℝ} (hM : 0 ≤ M) (l : Fin (r + 1)) : Integrable (fun z => Real.exp (-(M * dent Δ t l z))) (stdGaussian (Ev r)) := by
  refine Integrable.mono' (integrable_const (1:ℝ)) (Real.continuous_exp.comp (dent_tame Δ t hM l).continuous).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM (dent_nonneg Δ t l z)))

theorem dent_step (hε : 0 < ε) (l : Fin (r + 1)) (x v : Ev r) :
    -(2 / ε * chip Δ t l (x + ε • v)) - ⟪v, ε • v⟫ / 2 ≤ -(2 / ε * dent Δ t l x) := by
  have h1 := norm_sub_norm_le (Δ.push t l x) (Δ.push t l (x + ε • v))
  have h2 := h1.trans (Δ.push_lip x (x + ε • v))
  rw [sub_add_cancel_left, norm_neg] at h2
  have h3 := small_square (norm_nonneg (Δ.push t l (x + ε • v))) (norm_nonneg (Δ.push t l x)) (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 / ε)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [norm_smul, Real.norm_of_nonneg hε.le, mul_add] at h4
  have e : 2 / ε * ((ε * ‖v‖) ^ 2 / 4) = ε * ‖v‖ ^ 2 / 2 := by field_simp; ring
  rw [e] at h4
  simp only [chip, dent]
  linarith

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **The cost of a correction at the growing price** is at least the loss of a capped squared distance. -/
theorem melt_cost (Y : System (melt r ε hε) (coin r) μ) {D : Ω → Ev r} (hD : Meets Y.flow Δ t D) :
    2 * (((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, (1 - Real.exp (-(2 / ε * dent Δ t l z))) ∂(stdGaussian (Ev r))) ≤ Y.cost D := by
  have hM : 0 ≤ 2 / ε := by positivity
  let H := glue (2 / ε) fun l z => -(2 / ε * chip Δ t l z)
  let G := glue (2 / ε) fun l z => -(2 / ε * dent Δ t l z)
  have hH : BL (2 / ε + 2 * (2 / ε)) (2 / ε) H := glue_BL hM hM (chip_tame Δ t hM)
  have hG : BL (2 / ε + 2 * (2 / ε)) (2 / ε) G := glue_BL hM hM (dent_tame Δ t hM)
  have hDm : Measurable[Y.F (melt r ε hε).m] D := by
    have h := hD.1
    have e : Y.flow.F 1 = Y.F (melt r ε hε).m := congrArg Y.F (mul_one _)
    rwa [e] at h
  have hmark : ∀ᵐ ω ∂μ, ∃ i, Y.mark ω = tag i := by
    have h : ∀ᵐ x ∂(μ.map Y.mark), ∃ i, x = tag i := by rw [Y.mark_law]; exact lab_ae fun i => ⟨i, rfl⟩
    exact ae_of_ae_map (Y.mark_meas.mono (Y.F.le _) le_rfl).aemeasurable h
  have hzero : ∫ ω, H (toLp 2 (Y.mark ω, Y.B (melt r ε hε).m ω + (1:ℝ) • D ω)) ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hmark, hD.2.2] with ω ⟨i, hi⟩ h2
    have e : Y.flow.B 1 = Y.B (melt r ε hε).m := congrArg Y.B (mul_one _)
    have e2 : Y.flow.mark ω = tag i := hi
    rw [e, e2, lab_tag] at h2
    have h3 : Δ.push t i (Y.B (melt r ε hε).m ω + D ω) = 0 := by
      have := Δ.push_least h2 (Y.B (melt r ε hε).m ω + D ω)
      rw [sub_self, norm_zero] at this
      have h4 : ‖Δ.push t i (Y.B (melt r ε hε).m ω + D ω)‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖Y.B (melt r ε hε).m ω + D ω - Δ.near t i (Y.B (melt r ε hε).m ω + D ω)‖]) (sq_nonneg _)
      simpa using h4
    rw [hi, one_smul]
    refine (glue_tag hM (chip_tame Δ t hM) i _).trans ?_
    simp [chip, h3]
  have hchain : ∫ θ, chain (coarse (melt r ε hε).lam (melt r ε hε).a (melt r ε hε).m) (fun x => G (toLp 2 (θ, x))) 0 ∂(coin r) =
      ((r:ℝ) + 1)⁻¹ * ∑ l, Real.log (∫ z, Real.exp (-(2 / ε * dent Δ t l z)) ∂(stdGaussian (Ev r))) := by
    rw [(coin_int _).2, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    have e : coarse (melt r ε hε).lam (melt r ε hε).a (melt r ε hε).m = [((1:ℝ), gau (1 : Mt r))] := rfl
    rw [e]
    simp only [chain, lm, one_ne_zero, if_false, inv_one, one_mul, zero_add, gau_one]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg Real.exp (glue_tag hM (dent_tame Δ t hM) l z)
  have key : ∀ η > 0, -(1 / 2 * (Y.cost D + η)) ≤ ((r:ℝ) + 1)⁻¹ * ∑ l, Real.log (∫ z, Real.exp (-(2 / ε * dent Δ t l z)) ∂(stdGaussian (Ev r))) := by
    intro η hη
    obtain ⟨n, hn, h4⟩ := Y.grid_le_cost hD.2.1 hη
    have h6 := Y.fit_le 1 hD.2.1 hDm hH (f := fun θ x => G (toLp 2 (θ, x))) (test_meas hG) hG.section (fun θ x v => by
      have e : act (melt r ε hε).final v = ε • v := by
        show act (ε • (1 : Mt r)) v = _
        rw [act_smul, act_one]
      rw [e, sub_le_iff_le_add]
      refine glue_mono (fun l => ?_) (by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; positivity) θ
      exact sub_le_iff_le_add.mp (dent_step Δ t hε l x v)) hn
    rw [hzero, hchain] at h6
    have := h4 n le_rfl
    linarith
  have hlog (l : Fin (r + 1)) : Real.log (∫ z, Real.exp (-(2 / ε * dent Δ t l z)) ∂(stdGaussian (Ev r))) ≤
      -∫ z, (1 - Real.exp (-(2 / ε * dent Δ t l z))) ∂(stdGaussian (Ev r)) := by
    have hi := soft_int Δ t hM l
    refine (Real.log_le_sub_one_of_pos (integral_exp_pos hi)).trans (le_of_eq ?_)
    rw [integral_sub (integrable_const _) hi]; simp
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => hlog l) (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  rw [Finset.sum_neg_distrib, mul_neg] at h1
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := (key η hη).trans h1
  linarith
end Multi
#print axioms Multi.melt_cost
