import Pursuit.TrimRows
import Pursuit.Net
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! The operator norm of a Gaussian matrix with `n` rows and at most `K n`
columns is at most a constant times the square root of `n`, except on an event
of probability at most `exp (-n)`. -/
open MeasureTheory ProbabilityTheory Set WithLp Module
open scoped ENNReal NNReal RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {n : ℕ}

/-- The matrix with rows `X i` as an operator. -/
def scores (X : Fin n → E) : E →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => toLp 2 fun i => ⟪X i, v⟫
      map_add' := fun v w => by ext i; simp [inner_add_right]
      map_smul' := fun c v => by ext i; simp [inner_smul_right] }

theorem scores_apply (X : Fin n → E) (v : E) (i : Fin n) : scores X v i = ⟪X i, v⟫ := rfl

theorem scores_sq (X : Fin n → E) (v : E) : ‖scores X v‖ ^ 2 = ∑ i, ⟪X i, v⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]; rfl

theorem scores_lip {y : E} (hy : ‖y‖ = 1) :
    LipschitzWith 1 (fun x : PiLp 2 fun _ : Fin n => E => ‖scores (ofLp x) y‖) := by
  refine LipschitzWith.of_le_add_mul 1 fun x z => ?_
  have h1 : ‖scores (ofLp x) y‖ ≤ ‖scores (ofLp z) y‖ + ‖scores (ofLp (x - z)) y‖ := by
    have : scores (ofLp x) y = scores (ofLp z) y + scores (ofLp (x - z)) y := by
      ext i; simp [scores_apply, inner_sub_left]
    rw [this]; exact norm_add_le _ _
  refine h1.trans (add_le_add le_rfl ?_)
  rw [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [scores_sq, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  have := abs_real_inner_le_norm (ofLp (x - z) i) y
  rwa [hy, mul_one] at this

theorem scores_mean {y : E} (hy : ‖y‖ = 1) :
    ∫ x, ‖scores (ofLp x) y‖ ∂(stdGaussian (PiLp 2 fun _ : Fin n => E)) ≤ Real.sqrt n := by
  set γ := stdGaussian (PiLp 2 fun _ : Fin n => E)
  let f (x : PiLp 2 fun _ : Fin n => E) : ℝ := ‖scores (ofLp x) y‖
  have hc : Continuous f := (scores_lip hy).continuous
  have hi : Integrable f γ := lipschitz_integrable (scores_lip hy)
  have hl : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂γ ≤ n := by
    have h := rows_energy_le (E := E) (ι := Fin n) (A := innerSL ℝ y) (by rw [innerSL_apply_norm, hy])
    have hγ : γ = (rows (Fin n) E).map (toLp 2) := (rows_law _).symm
    rw [hγ, lintegral_map (hc.measurable.pow_const 2).ennreal_ofReal (WithLp.measurable_toLp 2 _)]
    refine le_trans (le_of_eq (lintegral_congr fun X => ?_)) (h.trans (le_of_eq (by simp)))
    have e : f (toLp 2 X) ^ 2 = ∑ i, ⟪X i, y⟫ ^ 2 := scores_sq X y
    rw [e, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [innerSL_apply_apply, real_inner_comm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      Real.norm_eq_abs, sq_abs]
  have hsq : Integrable (fun x => f x ^ 2) γ := by
    refine ⟨(hc.pow 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact hl.trans_lt (ENNReal.natCast_lt_top n)
  have h2 : ∫ x, f x ^ 2 ∂γ ≤ n := by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
      (hc.pow 2).aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg n) (by rw [ENNReal.ofReal_natCast]; exact hl)
  have h3 : (∫ x, f x ∂γ) ^ 2 ≤ ∫ x, f x ^ 2 ∂γ :=
    (Even.convexOn_pow even_two).map_integral_le (continuous_pow 2).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hi hsq
  exact Real.le_sqrt_of_sq_le (h3.trans h2)

/-- Tail in one direction. -/
theorem scores_tail {y : E} (hy : ‖y‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    rows (Fin n) E {X | (1 + s) * Real.sqrt n ≤ ‖scores X y‖} ≤
      ENNReal.ofReal (Real.exp (-(2 / Real.pi ^ 2 * s ^ 2 * n))) := by
  have conc := gaussian_concentration (scores_lip (n := n) hy)
  have h := conc.measure_ge_le (mul_nonneg hs (Real.sqrt_nonneg n))
  have hc : ((((Real.pi ^ 2 / 4).toNNReal * 1 ^ 2 : ℝ≥0)) : ℝ) = Real.pi ^ 2 / 4 := by
    rw [one_pow, mul_one, Real.coe_toNNReal _ (by positivity)]
  have hr : -(s * Real.sqrt n) ^ 2 / (2 * (Real.pi ^ 2 / 4)) = -(2 / Real.pi ^ 2 * s ^ 2 * n) := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; field_simp; ring
  rw [hc, hr] at h
  have hmap (A : Set (PiLp 2 fun _ : Fin n => E)) :
      stdGaussian (PiLp 2 fun _ : Fin n => E) A = rows (Fin n) E (toLp 2 ⁻¹' A) := by
    rw [← rows_law]; exact (MeasurableEquiv.toLp 2 (Fin n → E)).map_apply A
  refine (measure_mono fun X hX => ?_).trans ((hmap _).symm.trans_le ((ofReal_measureReal
    (measure_ne_top _ _)).symm.trans_le (ENNReal.ofReal_le_ofReal h)))
  have := scores_mean (n := n) hy
  simp only [mem_ofPred_eq, mem_preimage] at hX ⊢
  linarith

/-- The constant in the operator bound. -/
def opConst (K : ℝ) : ℝ := 2 * (1 + Real.pi * (1 + K))

theorem op_tail {K : ℝ} (hK : 0 ≤ K) (hd : (finrank ℝ E : ℝ) ≤ K * n) :
    rows (Fin n) E {X | ∃ v : E, opConst K * Real.sqrt n * ‖v‖ < ‖scores X v‖} ≤
      ENNReal.ofReal (Real.exp (-n)) := by
  set s : ℝ := Real.pi * (1 + K) with hs
  have hs0 : 0 ≤ s := by positivity
  obtain ⟨N, h1, h2, h3⟩ := exists_net (S := Metric.sphere (0 : E) 1) zero_le_one
    (show (0:ℝ) < 1 / 2 by norm_num) fun x hx => (mem_sphere_zero_iff_norm.mp hx).le
  have hsub : {X : Fin n → E | ∃ v : E, opConst K * Real.sqrt n * ‖v‖ < ‖scores X v‖} ⊆
      ⋃ y ∈ N, {X | (1 + s) * Real.sqrt n ≤ ‖scores X y‖} := by
    intro X hX
    by_contra hcon
    simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at hcon
    obtain ⟨v, hv⟩ := hX
    have hT : ‖scores X‖ ≤ (1 + s) * Real.sqrt n + ‖scores X‖ / 2 := by
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun x hx => ?_
      obtain ⟨y, hy, hxy⟩ := h2 x (mem_sphere_zero_iff_norm.mpr hx)
      have e : scores X x = scores X y + scores X (x - y) := by rw [← map_add]; congr 1; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add (hcon y hy).le ?_)
      refine ((scores X).le_opNorm _).trans ?_
      rw [← dist_eq_norm]
      have := mul_le_mul_of_nonneg_left hxy (norm_nonneg (scores X))
      linarith
    have h4 : ‖scores X‖ ≤ opConst K * Real.sqrt n := by rw [opConst, ← hs]; linarith
    have := (scores X).le_opNorm v
    exact absurd (this.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg v))) (not_le.mpr hv)
  have hlog : Real.log 5 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hcard : (N.card : ℝ) ≤ Real.exp (2 * K * n) := by
    refine h3.trans ?_
    have e : (1 + 2 * 1 / (1 / 2) : ℝ) = Real.exp (Real.log 5) := by rw [Real.exp_log]; norm_num; norm_num
    rw [e, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc (finrank ℝ E : ℝ) * Real.log 5 ≤ finrank ℝ E * 2 :=
          mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
      _ ≤ _ := by linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc ∑ y ∈ N, rows (Fin n) E {X | (1 + s) * Real.sqrt n ≤ ‖scores X y‖}
      ≤ N.card • ENNReal.ofReal (Real.exp (-(2 / Real.pi ^ 2 * s ^ 2 * n))) :=
        Finset.sum_le_card_nsmul _ _ _ fun y hy => scores_tail (mem_sphere_zero_iff_norm.mp (h1 y hy)) hs0
    _ ≤ ENNReal.ofReal (Real.exp (-n)) := by
        rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        refine (mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le).trans ?_
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have e : 2 / Real.pi ^ 2 * s ^ 2 = 2 * (1 + K) ^ 2 := by rw [hs]; field_simp
        rw [e]
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        have : 0 ≤ (1 + 2 * K + 2 * K ^ 2) * n := by positivity
        nlinarith

end Projection.Law
#print axioms Projection.Law.scores_tail
#print axioms Projection.Law.op_tail
