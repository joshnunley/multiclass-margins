import Pursuit.LogMean
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Tilted
/-! Shift of a Gaussian vector, and the lower bound for a logarithmic mean by a
controlled average. -/
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped RealInnerProductSpace MatrixOrder
noncomputable section
namespace Projection.Law

section Standard
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Exponential moment with a real and an imaginary direction. -/
theorem std_exp (h t : E) : ∫ x, Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) ∂(stdGaussian E) =
    Complex.exp (((‖h‖ ^ 2 - ‖t‖ ^ 2) / 2 : ℝ) + ((⟪h, t⟫ : ℝ) : ℂ) * Complex.I) := by
  let b := stdOrthonormalBasis ℝ E
  have hc : Continuous fun x : E => Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by fun_prop
  rw [stdGaussian, integral_map (Measurable.aemeasurable (by fun_prop)) hc.aestronglyMeasurable]
  have e (x : Fin (Module.finrank ℝ E) → ℝ) :
      Complex.exp (((⟪∑ i, x i • b i, h⟫ : ℝ) : ℂ) + ((⟪∑ i, x i • b i, t⟫ : ℝ) : ℂ) * Complex.I) =
        ∏ i, Complex.exp (((⟪b i, h⟫ : ℝ) + (⟪b i, t⟫ : ℝ) * Complex.I) * (x i : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    simp only [sum_inner, real_inner_smul_left, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [show stdOrthonormalBasis ℝ E = b from rfl, e]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (μ := fun _ => gaussianReal 0 1)
    (f := fun i (y : ℝ) => Complex.exp (((⟪b i, h⟫ : ℝ) + (⟪b i, t⟫ : ℝ) * Complex.I) * (y : ℂ)))]
  have g (z : ℂ) : ∫ y : ℝ, Complex.exp (z * (y : ℂ)) ∂(gaussianReal 0 1) = Complex.exp (z ^ 2 / 2) := by
    have := complexMGF_id_gaussianReal (μ := 0) (v := 1) z
    simpa [complexMGF] using this
  simp_rw [g]
  rw [← Complex.exp_sum]
  congr 1
  have h1 : ‖h‖ ^ 2 = ∑ i, ⟪b i, h⟫ ^ 2 := (b.sum_sq_inner_right h).symm
  have h2 : ‖t‖ ^ 2 = ∑ i, ⟪b i, t⟫ ^ 2 := (b.sum_sq_inner_right t).symm
  have h3 : ⟪h, t⟫ = ∑ i, ⟪b i, h⟫ * ⟪b i, t⟫ := by
    rw [← b.sum_inner_mul_inner h t]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]
  rw [h1, h2, h3]
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := Complex.I_sq
  linear_combination (((⟪b i, t⟫ : ℝ) : ℂ) ^ 2 / 2) * this

theorem std_exp_real (h : E) : ∫ x, Real.exp ⟪x, h⟫ ∂(stdGaussian E) = Real.exp (‖h‖ ^ 2 / 2) := by
  have := std_exp h 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero] at this
  rw [← Complex.ofReal_inj, Complex.ofReal_exp, ← this, ← integral_complex_ofReal]
  simp

theorem std_exp_int (h : E) : Integrable (fun x => Real.exp ⟪x, h⟫) (stdGaussian E) := by
  by_contra hh
  have := std_exp_real h
  rw [integral_undef hh] at this
  exact (Real.exp_pos _).ne this

/-- The exponential tilt of a standard Gaussian is a shift. -/
theorem std_tilt (h : E) : (stdGaussian E).tilted (fun x => ⟪x, h⟫) = (stdGaussian E).map (fun x => x + h) := by
  have := isProbabilityMeasure_tilted (std_exp_int h)
  have : IsProbabilityMeasure ((stdGaussian E).map (fun x => x + h)) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, charFun_apply, integral_tilted, integral_map (by fun_prop) (by fun_prop)]
  have e1 (x : E) : (Real.exp ⟪x, h⟫ / ∫ y, Real.exp ⟪y, h⟫ ∂(stdGaussian E)) • Complex.exp (⟪x, t⟫ * Complex.I) =
      Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ)) *
        Complex.exp (((⟪x, h⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [std_exp_real, ← Real.exp_sub, Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 (x : E) : Complex.exp (⟪x + h, t⟫ * Complex.I) =
      Complex.exp (((⟪h, t⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪x, 0⟫ : ℝ) : ℂ) + ((⟪x, t⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, inner_add_left]
    congr 1; push_cast; simp; ring
  simp_rw [e1, e2]
  rw [integral_const_mul, integral_const_mul, std_exp, std_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  simp only [norm_zero, inner_zero_left]
  push_cast; ring

/-- Lower bound for the log of an exponential integral by a shifted average. -/
theorem std_gibbs {ψ : E → ℝ} (hψ : Bdd ψ) (h : E) :
    ∫ x, ψ (x + h) ∂(stdGaussian E) - ‖h‖ ^ 2 / 2 ≤ Real.log (∫ x, Real.exp (ψ x) ∂(stdGaussian E)) := by
  set γ := stdGaussian E
  have hb : Bdd fun x => ψ (x + h) := ⟨hψ.1.comp (measurable_add_const h), hψ.2.imp fun B hB x => hB _⟩
  set m := ∫ x, ψ (x + h) ∂γ with hm
  have i0 : Integrable (fun x : E => ⟪x, h⟫) γ := by
    have : Integrable (fun x : E => x) γ := IsGaussian.integrable_id
    exact this.inner_const h
  have m0 : ∫ x : E, ⟪x, h⟫ ∂γ = 0 := by
    have := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := γ)) h
    simp only [id_eq] at this
    simp_rw [real_inner_comm h] at this ⊢
    rw [this, show ∫ x, x ∂γ = 0 from integral_id_stdGaussian, inner_zero_right]
  -- change of measure
  have key : ∫ x, Real.exp (ψ x) ∂γ = ∫ x, Real.exp (ψ (x + h) - ⟪x, h⟫ - ‖h‖ ^ 2 / 2) ∂γ := by
    have h1 : ∫ x, Real.exp (ψ x - ⟪x, h⟫) ∂(γ.tilted fun x => ⟪x, h⟫) =
        ∫ x, Real.exp (ψ (x + h) - ⟪x + h, h⟫) ∂γ := by
      rw [std_tilt, integral_map (by fun_prop)]
      exact (Real.measurable_exp.comp (hψ.1.sub (by fun_prop))).aestronglyMeasurable
    rw [integral_tilted, std_exp_real] at h1
    have h2 (x : E) : (Real.exp ⟪x, h⟫ / Real.exp (‖h‖ ^ 2 / 2)) • Real.exp (ψ x - ⟪x, h⟫) =
        Real.exp (-(‖h‖ ^ 2 / 2)) * Real.exp (ψ x) := by
      rw [smul_eq_mul, ← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h3 (x : E) : Real.exp (ψ (x + h) - ⟪x, h⟫ - ‖h‖ ^ 2 / 2) =
        Real.exp (‖h‖ ^ 2 / 2) * Real.exp (ψ (x + h) - ⟪x + h, h⟫) := by
      rw [← Real.exp_add, inner_add_left, real_inner_self_eq_norm_sq]; congr 1; ring
    simp_rw [h2] at h1
    simp_rw [h3]
    rw [integral_const_mul] at h1 ⊢
    rw [← h1, ← mul_assoc, ← Real.exp_add]; simp
  have hint : Integrable (fun x => Real.exp (ψ (x + h) - ⟪x, h⟫ - ‖h‖ ^ 2 / 2)) γ := by
    obtain ⟨B, hB⟩ := hb.2
    refine ((std_exp_int (-h)).const_mul (Real.exp B)).mono'
      (Real.measurable_exp.comp ((hb.1.sub (by fun_prop)).sub measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := (abs_le.mp (hB x)).2
    rw [inner_neg_right]; nlinarith [sq_nonneg ‖h‖]
  rw [Real.le_log_iff_exp_le (by rw [key]; exact integral_exp_pos hint), key]
  have h4 : ∫ x, Real.exp (m - ‖h‖ ^ 2 / 2) * (1 + (ψ (x + h) - ⟪x, h⟫ - m)) ∂γ = Real.exp (m - ‖h‖ ^ 2 / 2) := by
    have a1 : Integrable (fun x => ψ (x + h) - ⟪x, h⟫) γ := hb.int.sub i0
    have a2 : Integrable (fun x => ψ (x + h) - ⟪x, h⟫ - m) γ := a1.sub (integrable_const _)
    rw [integral_const_mul, integral_add (integrable_const _) a2, integral_sub a1 (integrable_const _),
      integral_sub hb.int i0, m0, ← hm]
    simp
  rw [← h4]
  refine integral_mono (((integrable_const _).add ((hb.int.sub i0).sub (integrable_const _))).const_mul _) hint fun x => ?_
  have h5 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (ψ (x + h) - ⟪x, h⟫ - m)) (Real.exp_pos (m - ‖h‖ ^ 2 / 2)).le
  rw [← Real.exp_add] at h5
  calc _ = Real.exp (m - ‖h‖ ^ 2 / 2) * (ψ (x + h) - ⟪x, h⟫ - m + 1) := by ring
    _ ≤ _ := h5
    _ = _ := by congr 1; ring
end Standard

variable {r : ℕ}

/-- A matrix acting on Euclidean vectors. -/
abbrev act (a : Matrix (Fin r) (Fin r) ℝ) : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  toEuclideanCLM (𝕜 := ℝ) a

theorem act_mul (a b : Matrix (Fin r) (Fin r) ℝ) (x : EuclideanSpace ℝ (Fin r)) : act (a * b) x = act a (act b x) := by
  rw [act, map_mul]; rfl

theorem act_symm {a : Matrix (Fin r) (Fin r) ℝ} (h : a.IsHermitian) (x y : EuclideanSpace ℝ (Fin r)) :
    ⟪act a x, y⟫ = ⟪x, act a y⟫ := by
  have h1 : star a = a := h
  have h2 : ContinuousLinearMap.adjoint (act a) = act a := by
    rw [← ContinuousLinearMap.star_eq_adjoint, act, ← map_star, h1]
  rw [← ContinuousLinearMap.adjoint_inner_right, h2]

/-- Gaussian law with covariance `a`. -/
abbrev gau (a : Matrix (Fin r) (Fin r) ℝ) : Measure (EuclideanSpace ℝ (Fin r)) := multivariateGaussian 0 a

/-- A drift of the form `m a v` with its quadratic price bounds the logarithmic
mean of mass `m` from below. -/
theorem lm_drift {m : ℝ} (hm : 0 ≤ m) {a : Matrix (Fin r) (Fin r) ℝ} (ha : a.PosSemidef)
    {f : EuclideanSpace ℝ (Fin r) → ℝ} (hf : Bdd f) (v : EuclideanSpace ℝ (Fin r)) :
    ∫ g, f (g + m • act a v) ∂(gau a) - m / 2 * ⟪v, act a v⟫ ≤ lm m (gau a) f := by
  set s := CFC.sqrt a with hs
  have hss : s * s = a := CFC.sqrt_mul_sqrt_self a (Matrix.nonneg_iff_posSemidef.mpr ha)
  have hsh : s.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg a)).1
  have hg : gau a = (stdGaussian (EuclideanSpace ℝ (Fin r))).map (act s) := by
    rw [gau, multivariateGaussian]; congr 1; funext x; rw [zero_add]
  have hsm : Measurable (act s) := (act s).continuous.measurable
  rcases hm.eq_or_lt with rfl | hm0
  · simp [lm]
  have j1 : ∫ g, f (g + m • act a v) ∂((stdGaussian (EuclideanSpace ℝ (Fin r))).map (act s)) =
      ∫ x, f (act s x + m • act a v) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) :=
    integral_map (f := fun g => f (g + m • act a v)) hsm.aemeasurable
      (hf.1.comp (measurable_add_const _)).aestronglyMeasurable
  have j2 : ∫ g, Real.exp (m * f g) ∂((stdGaussian (EuclideanSpace ℝ (Fin r))).map (act s)) =
      ∫ x, Real.exp (m * f (act s x)) ∂(stdGaussian (EuclideanSpace ℝ (Fin r))) :=
    integral_map (f := fun g => Real.exp (m * f g)) hsm.aemeasurable
      (Real.measurable_exp.comp (measurable_const.mul hf.1)).aestronglyMeasurable
  rw [lm, if_neg hm0.ne', hg, j1, j2]
  have hψ : Bdd fun x => m * f (act s x) := by
    obtain ⟨h1, B, hB⟩ := hf
    exact ⟨measurable_const.mul (h1.comp hsm), |m| * B, fun x => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)⟩
  have h := std_gibbs hψ (m • act s v)
  have e1 (x : EuclideanSpace ℝ (Fin r)) : act s (x + m • act s v) = act s x + m • act a v := by
    rw [map_add, map_smul, ← act_mul, hss]
  have e2 : ‖m • act s v‖ ^ 2 = m ^ 2 * ⟪v, act a v⟫ := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← real_inner_self_eq_norm_sq, act_symm hsh, ← act_mul, hss]
  simp_rw [e1] at h
  rw [integral_const_mul, e2] at h
  have h2 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hm0.le)
  refine (le_of_eq ?_).trans h2
  field_simp

end Projection.Law
#print axioms Projection.Law.std_tilt
#print axioms Projection.Law.lm_drift
