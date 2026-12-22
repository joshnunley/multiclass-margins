import Mehler
/-! A pair of frames whose overlap has norm at most `s ^ 2` is no more correlated than a pair of vectors with
scalar correlation `s ^ 2`. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- Pairs of score vectors as one vector. -/
abbrev Two (r : ℕ) := EuclideanSpace ℝ (Fin r ⊕ Fin r)

def pack (x y : Ev r) : Two r := toLp 2 (Sum.elim (ofLp x) (ofLp y))
def one (t : Two r) : Ev r := toLp 2 fun i => t (Sum.inl i)
def two (t : Two r) : Ev r := toLp 2 fun i => t (Sum.inr i)

theorem one_pack (x y : Ev r) : one (pack x y) = x := rfl
theorem two_pack (x y : Ev r) : two (pack x y) = y := rfl
theorem one_add (s t : Two r) : one (s + t) = one s + one t := rfl
theorem two_add (s t : Two r) : two (s + t) = two s + two t := rfl
theorem one_smul' (c : ℝ) (t : Two r) : one (c • t) = c • one t := rfl
theorem two_smul' (c : ℝ) (t : Two r) : two (c • t) = c • two t := rfl

theorem pack_inner (x y : Ev r) (t : Two r) : ⟪pack x y, t⟫ = ⟪x, one t⟫ + ⟪y, two t⟫ := by
  simp only [pack, one, two, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_sum_type]; rfl

theorem inner_one (t : Two r) (x : Ev r) : ⟪one t, x⟫ = ⟪t, pack x 0⟫ := by
  rw [real_inner_comm (pack x 0), pack_inner, inner_zero_left, add_zero, real_inner_comm]
theorem inner_two (t : Two r) (x : Ev r) : ⟪two t, x⟫ = ⟪t, pack 0 x⟫ := by
  rw [real_inner_comm (pack 0 x), pack_inner, inner_zero_left, zero_add, real_inner_comm]

theorem two_norm (t : Two r) : ‖t‖ ^ 2 = ‖one t‖ ^ 2 + ‖two t‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]; rfl

theorem pack_meas : Measurable fun p : Ev r × Ev r => pack p.1 p.2 := by
  refine (by fun_prop : Measurable (toLp 2 : (Fin r ⊕ Fin r → ℝ) → Two r)).comp (measurable_pi_iff.mpr fun i => ?_)
  rcases i with i | i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop

theorem one_meas : Measurable (one : Two r → Ev r) := by unfold one; fun_prop
theorem two_meas : Measurable (two : Two r → Ev r) := by unfold two; fun_prop

/-- A standard pair is two independent standard vectors. -/
theorem pack_law : ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))).map (fun p => pack p.1 p.2) = stdGaussian (Two r) := by
  have := Measure.isProbabilityMeasure_map (μ := (stdGaussian (Ev r)).prod (stdGaussian (Ev r))) pack_meas.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_apply, integral_map pack_meas.aemeasurable (by fun_prop)]
  simp_rw [pack_inner, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun x : Ev r => Complex.exp (⟪x, one t⟫ * Complex.I)) (fun y : Ev r => Complex.exp (⟪y, two t⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have := two_norm t
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, this]; push_cast; ring

/-- The covariance of the common part. -/
def hinge (s : ℝ) (R : Matrix (Fin r) (Fin r) ℝ) : Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) ℝ := fromBlocks (s ^ 2 • 1) R Rᵀ (s ^ 2 • 1)

theorem hinge_form (s : ℝ) (R : Matrix (Fin r) (Fin r) ℝ) (t : Two r) :
    ofLp t ⬝ᵥ hinge s R *ᵥ ofLp t = s ^ 2 * ‖t‖ ^ 2 + 2 * ⟪one t, app R (two t)⟫ := by
  have e : ofLp t = Sum.elim (ofLp (one t)) (ofLp (two t)) := by funext i; rcases i with i | i <;> rfl
  have h1 (x : Ev r) : ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, dotProduct]; exact Finset.sum_congr rfl fun i _ => (_root_.sq _).symm
  have h2 (x y : Ev r) : ofLp x ⬝ᵥ R *ᵥ ofLp y = ⟪x, app R y⟫ := by
    rw [app, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have h3 : ofLp (two t) ⬝ᵥ Rᵀ *ᵥ ofLp (one t) = ⟪one t, app R (two t)⟫ := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, h2]
  rw [hinge, e, fromBlocks_mulVec, sumElim_dotProduct_sumElim, two_norm]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, h1, h2, h3]
  ring

theorem hinge_psd {s : ℝ} {R : Matrix (Fin r) (Fin r) ℝ} (h : ∀ x y : Ev r, |⟪x, app R y⟫| ≤ s ^ 2 * (‖x‖ * ‖y‖)) : (hinge s R).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [hinge, IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]; simp
  · have h1 := hinge_form s R (toLp 2 x)
    have h2 := (abs_le.mp (h (one (toLp 2 x)) (two (toLp 2 x)))).1
    rw [star_trivial]
    change 0 ≤ ofLp (toLp 2 x : Two r) ⬝ᵥ hinge s R *ᵥ ofLp (toLp 2 x : Two r)
    rw [h1, two_norm]
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg (‖one (toLp 2 x : Two r)‖ - ‖two (toLp 2 x : Two r)‖))]

/-- The scores of one row under two frames: a common part and independent parts. -/
theorem twin_law {U V : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {s : ℝ} (hs : s ^ 2 ≤ 1)
    (h : ∀ x y : Ev r, |⟪x, app (Uᵀ * V) y⟫| ≤ s ^ 2 * (‖x‖ * ‖y‖)) :
    (stdGaussian (Ev d)).map (fun x => pack (app Uᵀ x) (app Vᵀ x)) =
      (multivariateGaussian 0 (hinge s (Uᵀ * V))).conv ((stdGaussian (Two r)).map (√(1 - s ^ 2) • ·)) := by
  have hc (W : Matrix (Fin r) (Fin d) ℝ) : Measurable fun x : Ev d => app W x := (app_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable fun x : Ev d => pack (app Uᵀ x) (app Vᵀ x) := pack_meas.comp ((hc _).prodMk (hc _))
  have := Measure.isProbabilityMeasure_map (μ := stdGaussian (Ev d)) hm.aemeasurable
  have : IsProbabilityMeasure ((stdGaussian (Two r)).map (√(1 - s ^ 2) • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_conv, charFun_multivariateGaussian (hinge_psd h), charFun_map_smul, charFun_stdGaussian, charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have h1 (x : Ev d) : ⟪pack (app Uᵀ x) (app Vᵀ x), t⟫ = ⟪x, app U (one t) + app V (two t)⟫ := by
    rw [pack_inner, inner_app, inner_app, transpose_transpose, transpose_transpose, inner_add_right]
  simp_rw [h1]
  rw [← charFun_apply, charFun_stdGaussian, ← Complex.exp_add]
  congr 1
  have h2 : ‖app U (one t) + app V (two t)‖ ^ 2 = ‖t‖ ^ 2 + 2 * ⟪one t, app (Uᵀ * V) (two t)⟫ := by
    rw [norm_add_sq_real, app_norm hU, app_norm hV, two_norm, inner_app, app_mul]; ring
  have h3 : ‖√(1 - s ^ 2) • t‖ ^ 2 = (1 - s ^ 2) * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith)]
  rw [hinge_form, ← Complex.ofReal_pow, ← Complex.ofReal_pow, h2, h3, inner_zero_right]
  push_cast; ring

/-- **Correlation of two frames.** The mean product of scores under two frames is at most that of a pair with scalar correlation. -/
theorem twin_le {U V : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {s : ℝ} (hs : s ^ 2 ≤ 1)
    (h : ∀ x y : Ev r, |⟪x, app (Uᵀ * V) y⟫| ≤ s ^ 2 * (‖x‖ * ‖y‖)) {g : Ev r → ℝ} (hg : Bdd g) :
    ∫ x, g (app Uᵀ x) * g (app Vᵀ x) ∂(stdGaussian (Ev d)) ≤
      ∫ z, (∫ w, g (s • z + √(1 - s ^ 2) • w) ∂(stdGaussian (Ev r))) ^ 2 ∂(stdGaussian (Ev r)) := by
  obtain ⟨hgm, B, hB⟩ := hg
  have hg : Bdd g := ⟨hgm, B, hB⟩
  set c := √(1 - s ^ 2) with hc
  set ν := multivariateGaussian 0 (hinge s (Uᵀ * V)) with hν
  have hcm (W : Matrix (Fin r) (Fin d) ℝ) : Measurable fun x : Ev d => app W x := (app_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hm : Measurable fun x : Ev d => pack (app Uᵀ x) (app Vᵀ x) := pack_meas.comp ((hcm _).prodMk (hcm _))
  let F (b : Ev r) : ℝ := ∫ w, g (b + c • w) ∂(stdGaussian (Ev r))
  have hFm : Measurable F := by
    have : Measurable fun p : Ev r × Ev r => g (p.1 + c • p.2) := hgm.comp (by fun_prop)
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hF : Bdd F := ⟨hFm, B, fun z => by
    refine (norm_integral_le_of_norm_le_const (μ := stdGaussian (Ev r)) (C := B) (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hB _))).trans ?_
    simp⟩
  have hG : Bdd fun t : Two r => g (one t) * g (two t) := Bdd.mul ⟨hgm.comp one_meas, B, fun t => hB _⟩ ⟨hgm.comp two_meas, B, fun t => hB _⟩
  have e1 : ∫ x, g (app Uᵀ x) * g (app Vᵀ x) ∂(stdGaussian (Ev d)) = ∫ a, F (one a) * F (two a) ∂ν := by
    have h1 : ∫ x, g (app Uᵀ x) * g (app Vᵀ x) ∂(stdGaussian (Ev d)) = ∫ t, g (one t) * g (two t) ∂((stdGaussian (Ev d)).map fun x => pack (app Uᵀ x) (app Vᵀ x)) := by
      rw [integral_map hm.aemeasurable hG.1.aestronglyMeasurable]; rfl
    have : IsProbabilityMeasure ((stdGaussian (Two r)).map (c • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
    rw [h1, twin_law hU hV hs h, Measure.conv, integral_map (by fun_prop) hG.1.aestronglyMeasurable]
    have h2 : Bdd fun p : Two r × Two r => g (one (p.1 + p.2)) * g (two (p.1 + p.2)) := ⟨hG.1.comp (by fun_prop), hG.2.imp fun B hB p => hB _⟩
    rw [integral_prod _ h2.int]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only
    have h3 : Measurable fun t : Two r => g (one (a + t)) * g (two (a + t)) := hG.1.comp (by fun_prop)
    have h4 : Measurable fun t : Two r => g (one (a + c • t)) * g (two (a + c • t)) := h3.comp (measurable_const_smul c)
    rw [integral_map (by fun_prop) h3.aestronglyMeasurable, ← pack_law]
    refine (integral_map pack_meas.aemeasurable h4.aestronglyMeasurable).trans ?_
    simp only [one_add, two_add, one_smul', two_smul', one_pack, two_pack]
    exact integral_prod_mul (fun w => g (one a + c • w)) (fun w => g (two a + c • w))
  have e2 {f : Two r → Ev r} (hf : Measurable f) {j : Ev r → Two r} (hj : ∀ a t, ⟪f a, t⟫ = ⟪a, j t⟫) (hq : ∀ t, ofLp (j t) ⬝ᵥ hinge s (Uᵀ * V) *ᵥ ofLp (j t) = s ^ 2 * ‖t‖ ^ 2) :
      ∫ a, F (f a) ^ 2 ∂ν = ∫ z, F (s • z) ^ 2 ∂(stdGaussian (Ev r)) := by
    have h1 : ν.map f = (stdGaussian (Ev r)).map (s • ·) := by
      have := Measure.isProbabilityMeasure_map (μ := ν) hf.aemeasurable
      have : IsProbabilityMeasure ((stdGaussian (Ev r)).map (s • ·)) := Measure.isProbabilityMeasure_map (by fun_prop)
      refine Measure.ext_of_charFun (funext fun t => ?_)
      rw [charFun_map_smul, charFun_stdGaussian, charFun_apply, integral_map hf.aemeasurable (by fun_prop)]
      simp_rw [hj]
      rw [← charFun_apply, charFun_multivariateGaussian (hinge_psd h), hq, inner_zero_right]
      congr 1
      rw [← Complex.ofReal_pow, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; push_cast; ring
    have h2 : Measurable fun b => F b ^ 2 := hFm.pow_const 2
    rw [← integral_map (φ := f) hf.aemeasurable h2.aestronglyMeasurable, h1, integral_map (by fun_prop) h2.aestronglyMeasurable]
  have q1 := e2 one_meas (j := fun t => pack t 0) inner_one (fun t => by
    rw [hinge_form, two_norm, one_pack, two_pack]; simp [app])
  have q2 := e2 two_meas (j := fun t => pack 0 t) inner_two (fun t => by
    rw [hinge_form, two_norm, one_pack, two_pack]; simp)
  have b1 : Bdd fun a => F (one a) := ⟨hFm.comp one_meas, hF.2.imp fun B hB a => hB _⟩
  have b2 : Bdd fun a => F (two a) := ⟨hFm.comp two_meas, hF.2.imp fun B hB a => hB _⟩
  have i1 : Integrable (fun a => F (one a) ^ 2) ν := (b1.mul b1).int.congr (Eventually.of_forall fun z => (_root_.sq _).symm)
  have i2 : Integrable (fun a => F (two a) ^ 2) ν := (b2.mul b2).int.congr (Eventually.of_forall fun z => (_root_.sq _).symm)
  rw [e1]
  calc _ ≤ ∫ a, (1 / 2 * F (one a) ^ 2 + 1 / 2 * F (two a) ^ 2) ∂ν :=
        integral_mono (b1.mul b2).int ((i1.const_mul _).add (i2.const_mul _)) fun a => by nlinarith [sq_nonneg (F (one a) - F (two a))]
    _ = _ := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, q1, q2]; ring
end Multi
#print axioms Multi.twin_le
