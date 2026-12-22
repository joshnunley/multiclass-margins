import Flag
import Tails
import Mehler
/-! The image of a fixed direction under a uniform frame is spread over the sphere. Its squared score along a fixed
vector is of order one over the dimension, with an exponential moment that does not depend on the dimension. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- The matrix of an isometry. -/
theorem turn_matrix (L : Ev d ≃ₗᵢ[ℝ] Ev d) : ∃ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 ∧ ∀ x, app R x = L x := by
  have h1 : Orthonormal ℝ fun j : Fin d => L (EuclideanSpace.basisFun (Fin d) ℝ j) :=
    (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp_linearIsometryEquiv L
  refine ⟨cols fun j => L (EuclideanSpace.basisFun (Fin d) ℝ j), cols_frame h1, fun x => ?_⟩
  have h2 : x = ∑ j, x j • EuclideanSpace.basisFun (Fin d) ℝ j := by
    have := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr x
    simpa using this.symm
  conv_rhs => rw [h2, map_sum]
  ext k
  simp only [app, cols, mulVec, dotProduct, Matrix.of_apply, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

section Law
variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

/-- Under a uniform frame only the length of the test vector matters. -/
theorem score_turn {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} (hσ : Projection.Rotation.Invariant σ) (e : Ev r) {p q : Ev d} (h : ‖p‖ = ‖q‖)
    {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) : ∫⁻ U, φ ⟪app U e, p⟫ ∂σ = ∫⁻ U, φ ⟪app U e, q⟫ ∂σ := by
  let L := (ℝ ∙ (p - q))ᗮ.reflection
  have hL : L p = q := Submodule.reflection_sub h
  obtain ⟨R, hR, hRL⟩ := turn_matrix L
  have hm (w : Ev d) : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => φ ⟪app U e, w⟫ := by
    have : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U e := app_cont.comp (continuous_id.prodMk continuous_const)
    exact hφ.comp (by fun_prop)
  rw [← (hσ.left R hR).lintegral_comp (hm q)]
  refine lintegral_congr fun U => ?_
  rw [app_mul, hRL, ← hL, L.inner_map_map]

theorem norm_second : ∫ x : Ev d, ‖x‖ ^ 2 ∂(stdGaussian (Ev d)) = d := by
  have h1 (i : Fin d) : ∫ x : Ev d, x i ^ 2 ∂(stdGaussian (Ev d)) = 1 := by
    have h2 := score_law (u := EuclideanSpace.single i (1:ℝ)) (by simp)
    have h3 : ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
      have := variance_fun_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral (by fun_prop)] at this
      simpa using this
    rw [← h3, ← h2, integral_map (by fun_prop) (by fun_prop)]
    simp [EuclideanSpace.inner_single_left]
  have h4 (i : Fin d) : Integrable (fun x : Ev d => x i ^ 2) (stdGaussian (Ev d)) := by
    by_contra hh
    have := h1 i
    rw [integral_undef hh] at this; exact zero_ne_one this
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ fun i _ => h4 i]
  simp [h1]

theorem score_gauss {w : Ev d} (hw : ‖w‖ = 1) {κ : ℝ} (hκ : κ ≤ 1 / 4) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (κ * ⟪w, x⟫ ^ 2)) ∂(stdGaussian (Ev d)) ≤ ENNReal.ofReal √2 := by
  have h1 := line_sq (c := 2 * κ) (by linarith)
  have h2 := line_sq_int (c := 2 * κ) (by linarith)
  have e (y : ℝ) : 2 * κ * y ^ 2 / 2 = κ * y ^ 2 := by ring
  simp only [e] at h1 h2
  have h3 : ∫⁻ x, ENNReal.ofReal (Real.exp (κ * ⟪w, x⟫ ^ 2)) ∂(stdGaussian (Ev d)) = ∫⁻ y, ENNReal.ofReal (Real.exp (κ * y ^ 2)) ∂(gaussianReal 0 1) := by
    rw [← score_law hw, lintegral_map (by fun_prop) (by fun_prop)]
  rw [h3, ← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun _ => (Real.exp_pos _).le), h1]
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

/-- **A uniform direction is spread out.** -/
theorem spread_even {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (hσ : Projection.Rotation.Invariant σ) {e : Ev r} (he : ‖e‖ = 1) {q : Ev d} (hq : ‖q‖ = 1)
    {κ : ℝ} (hκ : κ ≤ 1 / 4) : ∫⁻ U, ENNReal.ofReal (Real.exp (κ * d * ⟪app U e, q⟫ ^ 2)) ∂σ ≤ ENNReal.ofReal √2 := by
  set γ := stdGaussian (Ev d)
  have hc : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U e := app_cont.comp (continuous_id.prodMk continuous_const)
  have h1 : ∀ᵐ U ∂σ, ENNReal.ofReal (Real.exp (κ * d * ⟪app U e, q⟫ ^ 2)) ≤ ∫⁻ x : Ev d, ENNReal.ofReal (Real.exp (κ * ⟪app U e, ‖x‖ • q⟫ ^ 2)) ∂γ := by
    refine hσ.frame.mono fun U hU => ?_
    have hU1 : ‖app U e‖ = 1 := by rw [app_norm hU, he]
    set τ := ⟪app U e, q⟫ ^ 2 with hτ
    have hτ0 : 0 ≤ τ := sq_nonneg _
    have hτ1 : τ ≤ 1 := by
      have := abs_real_inner_le_norm (app U e) q
      rw [hU1, hq, mul_one] at this
      rw [hτ, ← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
    have e1 (x : Ev d) : κ * ⟪app U e, ‖x‖ • q⟫ ^ 2 = κ * τ * ‖x‖ ^ 2 := by rw [real_inner_smul_right]; ring
    simp only [e1]
    have hκτ : κ * τ < 1 / 2 := by nlinarith
    have i1 := exp_sq_int (r := d) hκτ
    rw [← ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have i2 : Integrable (fun x : Ev d => ‖x‖ ^ 2) γ := norm_pow_int 2
    have e2 : ∫ x : Ev d, Real.exp (κ * d * τ) * (1 + κ * τ * (‖x‖ ^ 2 - d)) ∂γ = Real.exp (κ * d * τ) := by
      have i3 : Integrable (fun x : Ev d => ‖x‖ ^ 2 - (d:ℝ)) γ := i2.sub (integrable_const _)
      rw [integral_const_mul, integral_add (integrable_const _) (i3.const_mul _), integral_const_mul, integral_sub i2 (integrable_const _), norm_second]
      simp
    rw [← e2]
    refine integral_mono (((integrable_const _).add ((i2.sub (integrable_const _)).const_mul _)).const_mul _) i1 fun x => ?_
    have e3 : κ * τ * ‖x‖ ^ 2 = κ * d * τ + κ * τ * (‖x‖ ^ 2 - d) := by ring
    simp only
    rw [e3, Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (κ * τ * (‖x‖ ^ 2 - d))]) (Real.exp_pos _).le
  have hφ : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (κ * y ^ 2)) := by fun_prop
  have : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  calc _ ≤ ∫⁻ U, ∫⁻ x : Ev d, ENNReal.ofReal (Real.exp (κ * ⟪app U e, ‖x‖ • q⟫ ^ 2)) ∂γ ∂σ := lintegral_mono_ae h1
    _ = ∫⁻ x : Ev d, ∫⁻ U, ENNReal.ofReal (Real.exp (κ * ⟪app U e, ‖x‖ • q⟫ ^ 2)) ∂σ ∂γ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable (hφ.comp (Continuous.measurable ?_)))
        exact (hc.comp continuous_fst).inner ((continuous_norm.comp continuous_snd).smul continuous_const)
    _ = ∫⁻ x : Ev d, ∫⁻ U, ENNReal.ofReal (Real.exp (κ * ⟪app U e, x⟫ ^ 2)) ∂σ ∂γ := by
        refine lintegral_congr fun x => score_turn hσ e ?_ hφ
        rw [norm_smul, hq, norm_norm, mul_one]
    _ = ∫⁻ U, ∫⁻ x : Ev d, ENNReal.ofReal (Real.exp (κ * ⟪app U e, x⟫ ^ 2)) ∂γ ∂σ := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable (hφ.comp (Continuous.measurable ?_)))
        exact (hc.comp continuous_snd).inner continuous_fst
    _ ≤ ∫⁻ _, ENNReal.ofReal √2 ∂σ := lintegral_mono_ae (hσ.frame.mono fun U hU => score_gauss (by rw [app_norm hU, he]) hκ)
    _ = _ := by rw [lintegral_const, measure_univ, mul_one]
end Law
end Multi
#print axioms Multi.spread_even
