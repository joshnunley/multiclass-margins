import Pursuit.Merge
import Pursuit.Quad
import Pursuit.Recur
import Pursuit.Scale
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
/-! Small changes of the steps of a recursion, and its last step at low temperature. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

theorem exp_quad (t : ℝ) : Real.exp t ≤ 1 + t + t ^ 2 * Real.exp |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
    have h1 : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
    have h2 : Real.exp t - 1 ≤ t * Real.exp t := by
      have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos t).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
      linarith
    nlinarith
  · have h1 : 1 - t ≤ Real.exp (-t) := by have := Real.add_one_le_exp (-t); linarith
    have h2 : Real.exp t * (1 - t) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have h3 : Real.exp t ≤ 1 + t + t ^ 2 := by
      have h4 : (1 + t + t ^ 2) * (1 - t) = 1 - t ^ 3 := by ring
      have h5 : 0 ≤ -t ^ 3 := by have := pow_nonneg (neg_nonneg.mpr h) 3; linarith [show (-t) ^ 3 = -t ^ 3 by ring]
      have h6 : 0 < 1 - t := by linarith
      by_contra hh
      have := mul_lt_mul_of_pos_right (not_le.mp hh) h6
      linarith
    have h7 : t ^ 2 ≤ t ^ 2 * Real.exp |t| :=
      le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (abs_nonneg _))
    linarith

section Pure
variable {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ] {u v : Ω → ℝ} {B Λ m : ℝ}

/-- Change of the function in mean. -/
theorem lm_L1 (hm : 0 ≤ m) (hΛ : m ≤ Λ) (hu : Bdd u) (hv : Bdd v) (hB : ∀ g, |u g| ≤ B) (hB' : ∀ g, |v g| ≤ B) :
    lm m γ u ≤ lm m γ v + Real.exp (2 * Λ * B) * ∫ g, |u g - v g| ∂γ := by
  have hd : Integrable (fun g => |u g - v g|) γ := (hu.sub hv).int.abs
  have hI : 0 ≤ ∫ g, |u g - v g| ∂γ := integral_nonneg fun _ => abs_nonneg _
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure γ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Classical.arbitrary Ω))
  have hE : 1 ≤ Real.exp (2 * Λ * B) := Real.one_le_exp (by have := hm.trans hΛ; positivity)
  rcases hm.eq_or_lt with rfl | hm0
  · simp only [lm, if_true]
    have h1 : ∫ g, u g ∂γ ≤ ∫ g, v g ∂γ + ∫ g, |u g - v g| ∂γ := by
      rw [← integral_add hv.int hd]
      exact integral_mono hu.int (hv.int.add hd) fun g => by have := le_abs_self (u g - v g); simp only; linarith
    nlinarith
  · simp only [lm, if_neg hm0.ne']
    set U := ∫ g, Real.exp (m * u g) ∂γ with hU
    set V := ∫ g, Real.exp (m * v g) ∂γ with hV
    have hU0 : 0 < U := exp_int_pos hu
    have hV0 : 0 < V := exp_int_pos hv
    have hVl : Real.exp (-(m * B)) ≤ V := by
      have := integral_mono (μ := γ) (integrable_const (Real.exp (-(m * B)))) (hv.exp m).int fun g =>
        Real.exp_le_exp.mpr (by have := (abs_le.mp (hB' g)).1; nlinarith : -(m * B) ≤ m * v g)
      simpa using this
    have hUV : U ≤ V + m * Real.exp (m * B) * ∫ g, |u g - v g| ∂γ := by
      rw [← integral_const_mul, ← integral_add (hv.exp m).int (hd.const_mul _)]
      refine integral_mono (hu.exp m).int ((hv.exp m).int.add (hd.const_mul _)) fun g => ?_
      simp only
      have h1 := Real.add_one_le_exp (m * v g - m * u g)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (m * u g)).le
      rw [← Real.exp_add, sub_add_cancel] at h2
      have h3 : Real.exp (m * u g) ≤ Real.exp (m * B) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_abs_le (hB g)) hm)
      have h4 : (m * u g - m * v g) * Real.exp (m * u g) ≤ m * |u g - v g| * Real.exp (m * B) := by
        have h5 : m * u g - m * v g ≤ m * |u g - v g| := by
          rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (le_abs_self _) hm
        calc _ ≤ m * |u g - v g| * Real.exp (m * u g) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      nlinarith
    have h1 : Real.log U ≤ Real.log V + m * (Real.exp (2 * Λ * B) * ∫ g, |u g - v g| ∂γ) := by
      have h2 := Real.log_le_sub_one_of_pos (div_pos hU0 hV0)
      rw [Real.log_div hU0.ne' hV0.ne'] at h2
      have h3 : U / V - 1 ≤ m * (Real.exp (2 * Λ * B) * ∫ g, |u g - v g| ∂γ) := by
        rw [div_sub_one hV0.ne', div_le_iff₀ hV0]
        have h4 : Real.exp (m * B) ≤ Real.exp (2 * Λ * B) * V := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hVl (Real.exp_pos _).le)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hm hI)
        nlinarith
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hm)
    rwa [mul_add, ← mul_assoc m⁻¹ m, inv_mul_cancel₀ hm0.ne', one_mul] at h2

theorem lm_mass_zero {δ : ℝ} (hδ : 0 ≤ δ) (hu : Bdd u) (hB : ∀ g, |u g| ≤ B) :
    lm δ γ u ≤ lm 0 γ u + δ * B ^ 2 * Real.exp (δ * B) := by
  rcases hδ.eq_or_lt with rfl | hδ0
  · simp
  simp only [lm, if_true, if_neg hδ0.ne']
  have h1 : ∫ g, Real.exp (δ * u g) ∂γ ≤ 1 + δ * ∫ g, u g ∂γ + δ ^ 2 * B ^ 2 * Real.exp (δ * B) := by
    have h2 : ∫ g, Real.exp (δ * u g) ∂γ ≤ ∫ g, (1 + δ * u g + δ ^ 2 * B ^ 2 * Real.exp (δ * B)) ∂γ := by
      refine integral_mono (hu.exp δ).int (((integrable_const _).add (hu.int.const_mul _)).add (integrable_const _)) fun g => ?_
      refine (exp_quad _).trans (add_le_add le_rfl ?_)
      have h3 : |δ * u g| ≤ δ * B := by rw [abs_mul, abs_of_pos hδ0]; exact mul_le_mul_of_nonneg_left (hB g) hδ
      have h4 : (δ * u g) ^ 2 ≤ δ ^ 2 * B ^ 2 := by
        rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      exact mul_le_mul h4 (Real.exp_le_exp.mpr h3) (Real.exp_pos _).le (by positivity)
    refine h2.trans (le_of_eq ?_)
    have h9 : Integrable (fun g => 1 + δ * u g) γ := (integrable_const _).add (hu.int.const_mul _)
    rw [integral_add h9 (integrable_const _),
      integral_add (integrable_const _) (hu.int.const_mul _), integral_const_mul]
    simp
  have h5 := Real.log_le_sub_one_of_pos (exp_int_pos (γ := γ) (m := δ) hu)
  have h6 : Real.log (∫ g, Real.exp (δ * u g) ∂γ) ≤ δ * (∫ g, u g ∂γ + δ * B ^ 2 * Real.exp (δ * B)) := by
    refine h5.trans ?_; nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 (inv_nonneg.mpr hδ)
  rwa [← mul_assoc, inv_mul_cancel₀ hδ0.ne', one_mul] at h7

theorem lm_mass_pos {m' : ℝ} (hm : 0 < m) (h : m ≤ m') (hu : Bdd u) (hB : ∀ g, |u g| ≤ B) :
    lm m' γ u ≤ lm m γ u + 2 * B * (m' - m) / m := by
  have hm' : 0 < m' := hm.trans_le h
  have hl := (abs_le.mp (lm_bound (γ := γ) hm.le hu hB)).1
  have e : m * lm m γ u = Real.log (∫ g, Real.exp (m * u g) ∂γ) := by
    rw [lm, if_neg hm.ne', ← mul_assoc, mul_inv_cancel₀ hm.ne', one_mul]
  have h1 : ∫ g, Real.exp (m' * u g) ∂γ ≤ Real.exp ((m' - m) * B) * ∫ g, Real.exp (m * u g) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono (hu.exp m').int ((hu.exp m).int.const_mul _) fun g => ?_
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (le_of_abs_le (hB g)) (sub_nonneg.mpr h)
    linarith
  have h2 := Real.log_le_log (exp_int_pos hu) h1
  rw [Real.log_mul (Real.exp_pos _).ne' (exp_int_pos hu).ne', Real.log_exp, ← e] at h2
  have hB0 : 0 ≤ B := by
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure γ
    exact (abs_nonneg _).trans (hB (Classical.arbitrary Ω))
  have h3 : lm m' γ u ≤ m'⁻¹ * ((m' - m) * B + m * lm m γ u) := by
    rw [lm, if_neg hm'.ne']; exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hm'.le)
  have h4 : m'⁻¹ * ((m' - m) * B + m * lm m γ u) ≤ lm m γ u + 2 * B * (m' - m) / m' := by
    rw [inv_mul_le_iff₀ hm']
    have : m' * (lm m γ u + 2 * B * (m' - m) / m') = m' * lm m γ u + 2 * B * (m' - m) := by field_simp
    rw [this]; nlinarith [sub_nonneg.mpr h]
  refine h3.trans (h4.trans (add_le_add le_rfl ?_))
  exact div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sub_nonneg.mpr h)) hm h

/-- The size of the change when the mass grows by `δ`. -/
def massErr (m B δ : ℝ) : ℝ := if m = 0 then δ * B ^ 2 * Real.exp (δ * B) else 2 * B * δ / m

theorem lm_mass {δ : ℝ} (hm : 0 ≤ m) (hδ : 0 ≤ δ) (hu : Bdd u) (hB : ∀ g, |u g| ≤ B) :
    lm (m + δ) γ u ≤ lm m γ u + massErr m B δ := by
  unfold massErr
  split_ifs with h
  · subst h; rw [zero_add]; exact lm_mass_zero hδ hu hB
  · have := lm_mass_pos (γ := γ) (lt_of_le_of_ne hm (Ne.symm h)) (by linarith : m ≤ m + δ) hu hB
    rwa [add_sub_cancel_left] at this

theorem massErr_tendsto (m B : ℝ) : Tendsto (massErr m B) (𝓝 0) (𝓝 0) := by
  unfold massErr
  split_ifs with h
  · have : Continuous fun δ : ℝ => δ * B ^ 2 * Real.exp (δ * B) := by fun_prop
    simpa using this.tendsto 0
  · have : Continuous fun δ : ℝ => 2 * B * δ / m := by fun_prop
    simpa using this.tendsto 0
end Pure

section Chain
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] {L B : ℝ}

/-- Errors of the steps add up. -/
theorem chain_close {st st' : ℕ → ℝ × Measure F} (hg : ∀ j, 0 ≤ (st j).1 ∧ IsProbabilityMeasure (st j).2)
    (hg' : ∀ j, 0 ≤ (st' j).1 ∧ IsProbabilityMeasure (st' j).2) {e : ℕ → ℝ} : ∀ {js : List ℕ},
    (∀ j ∈ js, ∀ f : F → ℝ, Tame L B f → ∀ y, lm (st' j).1 (st' j).2 (fun g => f (y + g)) ≤
      lm (st j).1 (st j).2 (fun g => f (y + g)) + e j) → ∀ f : F → ℝ, Tame L B f → ∀ y,
        chain (js.map st') f y ≤ chain (js.map st) f y + (js.map e).sum
  | [], _, f, _, y => by simp [chain]
  | j :: js, h, f, hf, y => by
    have ih := chain_close hg hg' (js := js) (fun i hi => h i (List.mem_cons_of_mem _ hi)) f hf
    have hG : Good (js.map st) := fun s hs => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact hg i
    have hG' : Good (js.map st') := fun s hs => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs; exact hg' i
    have := (hg' j).2
    have h1 := lm_le (γ := (st' j).2) (hg' j).1 ((chain_tame hf hG').bdd_shift y) ((chain_tame hf hG).bdd_shift y)
      fun g => ih (y + g)
    have h2 := h j List.mem_cons_self _ (chain_tame hf hG) y
    simp only [List.map_cons, chain, List.sum_cons]
    linarith
end Chain

variable {r : ℕ}

theorem gau_map {a : Mt r} (ha : a.PosSemidef) {T : Mt r} (hT : T.IsHermitian) : (gau a).map (act T) = gau (T * a * T) := by
  have hT' : (T * a * T).PosSemidef := by have := ha.mul_mul_conjTranspose_same T; rwa [hT.eq] at this
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (act T).continuous.measurable.aemeasurable (by fun_prop)]
  have e (x : Ev r) : ⟪act T x, t⟫ = ⟪x, act T t⟫ := act_symm hT x t
  simp_rw [e]
  rw [← charFun_apply, charFun_multivariateGaussian ha, charFun_multivariateGaussian hT', ← inner_toEuclideanCLM,
    ← inner_toEuclideanCLM]
  have h1 : ⟪act T t, act a (act T t)⟫ = ⟪t, act (T * a * T) t⟫ := by rw [act_symm hT, act_mul, act_mul]
  rw [h1]; simp

/-- Change of the covariance by a linear map near the identity. -/
theorem lm_cov {L B Λ m : ℝ} (hL : 0 ≤ L) (hm : 0 ≤ m) (hΛ : m ≤ Λ) {a T : Mt r} (ha : a.PosSemidef) (hT : T.IsHermitian)
    {f : Ev r → ℝ} (hf : Tame L B f) (y : Ev r) :
    lm m (gau (T * a * T)) (fun g => f (y + g)) ≤ lm m (gau a) (fun g => f (y + g)) +
      Real.exp (2 * Λ * B) * (L * ‖act T - act 1‖ * ∫ g, ‖g‖ ∂(gau a)) := by
  have hc := (act T).continuous.measurable
  have h1 : lm m (gau (T * a * T)) (fun g => f (y + g)) = lm m (gau a) fun g => f (y + act T g) := by
    have hb := hf.bdd_shift y
    unfold lm
    rw [← gau_map ha hT]
    split_ifs
    · exact integral_map hc.aemeasurable hb.1.aestronglyMeasurable
    · congr 2
      exact integral_map (f := fun g => Real.exp (m * f (y + g))) hc.aemeasurable (hb.exp m).1.aestronglyMeasurable
  rw [h1]
  have hb := hf.bdd_shift y
  have hb' : Bdd fun g => f (y + act T g) := ⟨hb.1.comp hc, B, fun _ => hf.bdd _⟩
  refine (lm_L1 hm hΛ hb' hb (fun _ => hf.bdd _) fun _ => hf.bdd _).trans (add_le_add le_rfl ?_)
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← integral_const_mul]
  refine integral_mono (hb'.sub hb).int.abs ((IsGaussian.integrable_id (μ := gau a)).norm.const_mul _) fun g => ?_
  have e : (y + act T g) - (y + g) = (act T - act 1 : Ev r →L[ℝ] Ev r) g := by
    have : act (1 : Mt r) g = g := by rw [act, map_one]; rfl
    rw [_root_.sub_apply, this]; abel
  have h2 := hf.lip (y + act T g) (y + g)
  have h3 := hf.lip (y + g) (y + act T g)
  rw [norm_sub_rev, e] at h3
  rw [e] at h2
  have h4 := mul_le_mul_of_nonneg_left ((act T - act 1 : Ev r →L[ℝ] Ev r).le_opNorm g) hL
  simp only
  rw [abs_le]; constructor <;> nlinarith

/-- Exponential moment of the squared norm. -/
theorem gauss_sq {s : ℝ} (hs : s < 1) :
    ∫ x, Real.exp (s * ‖x‖ ^ 2 / 2) ∂(stdGaussian (Ev r)) = (√((1 - s)⁻¹)) ^ r := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have e (x : Fin r → ℝ) : Real.exp (s * ‖(toLp 2 x : Ev r)‖ ^ 2 / 2) = ∏ i, Real.exp (s * x i ^ 2 / 2) := by
    rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ => gaussianReal 0 1) (f := fun _ (y : ℝ) => Real.exp (s * y ^ 2 / 2))]
  have g : ∫ y : ℝ, Real.exp (s * y ^ 2 / 2) ∂(gaussianReal 0 1) = √((1 - s)⁻¹) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    have e2 (y : ℝ) : gaussianPDFReal 0 1 y • Real.exp (s * y ^ 2 / 2) = (√(2 * Real.pi))⁻¹ * Real.exp (-((1 - s) / 2) * y ^ 2) := by
      rw [gaussianPDFReal_def, smul_eq_mul, mul_assoc, ← Real.exp_add]
      congr 2
      · simp
      · simp; ring
    simp_rw [e2]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1
    have : 1 - s ≠ 0 := by linarith
    field_simp
  simp [g]

theorem gauss_sq_int {s : ℝ} (hs : s < 1) : Integrable (fun x => Real.exp (s * ‖x‖ ^ 2 / 2)) (stdGaussian (Ev r)) := by
  by_contra hh
  have := gauss_sq (r := r) hs
  rw [integral_undef hh] at this
  have h1 : 0 < (1 - s)⁻¹ := inv_pos.mpr (by linarith)
  exact (pow_pos (Real.sqrt_pos.mpr h1) r).ne this
end Projection.Law
#print axioms Projection.Law.lm_L1
#print axioms Projection.Law.lm_mass
#print axioms Projection.Law.chain_close
#print axioms Projection.Law.lm_cov
#print axioms Projection.Law.gauss_sq_int
