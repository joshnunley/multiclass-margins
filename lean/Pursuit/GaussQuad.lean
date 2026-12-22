import Pursuit.GaussTilt
import Pursuit.StirMake
/-! **Gaussian integrals of quadratic exponents**, for independent rows. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Kronecker MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- One row of an array. -/
def line (y : n × r → ℝ) (a : n) : r → ℝ := fun γ => y (a, γ)

omit [Fintype n] [DecidableEq n] [DecidableEq r] [Fintype r] in
theorem line_sub (y z : n × r → ℝ) (a : n) : line (y - z) a = line y a - line z a := rfl

omit [DecidableEq r] in
theorem line_mul (S : Mat r) (y : n × r → ℝ) (a : n) : line (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ y) a = S *ᵥ line y a := by
  funext γ
  simp only [line, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a (fun b _ hb => Finset.sum_eq_zero fun δ _ => by rw [one_apply_ne hb.symm]; ring) (by simp)]
  simp

omit [DecidableEq n] [DecidableEq r] in
theorem line_dot (y z : n × r → ℝ) : y ⬝ᵥ z = ∑ a, line y a ⬝ᵥ line z a := by
  simp only [dotProduct, line, Fintype.sum_prod_type]

/-- A positive definite matrix is a square. -/
theorem posdef_factor {K : Mat r} (hK : K.PosDef) : ∃ S R : Mat r, K = Sᵀ * S ∧ S * R = 1 ∧ R * S = 1 ∧ K⁻¹ = R * Rᵀ ∧ R.det ^ 2 = (K.det)⁻¹ := by
  obtain ⟨S, hS⟩ : ∃ S : Mat r, K = Sᵀ * S := by
    have h0 : 0 ≤ K := nonneg_iff_posSemidef.mpr hK.posSemidef
    refine ⟨CFC.sqrt K, ?_⟩
    have s : (CFC.sqrt K)ᵀ = CFC.sqrt K := by simpa using (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg K)).isHermitian.eq
    rw [s, CFC.sqrt_mul_sqrt_self K h0]
  have d : K.det = S.det ^ 2 := by rw [hS, det_mul, det_transpose, sq]
  have d0 : S.det ≠ 0 := fun h => hK.det_pos.ne' (by rw [d, h]; ring)
  have u : IsUnit S.det := isUnit_iff_ne_zero.mpr d0
  have a := mul_nonsing_inv S u
  have b := nonsing_inv_mul S u
  refine ⟨S, S⁻¹, hS, a, b, ?_, ?_⟩
  · refine inv_eq_right_inv ?_
    rw [hS, Matrix.mul_assoc, ← Matrix.mul_assoc S, a, Matrix.one_mul, ← transpose_mul, b, transpose_one]
  · rw [det_nonsing_inv, Ring.inverse_eq_inv, inv_pow, d]

/-- **A Gaussian integral with a quadratic weight**, for a general integrand. -/
theorem gauss_weight {K : Mat r} (hK : K.PosDef) (p : n × r → ℝ) : ∃ R : Mat r, K⁻¹ = R * Rᵀ ∧ ∀ {g : (n × r → ℝ) → ℝ≥0∞}, Measurable g →
    ∫⁻ y, g y * ENNReal.ofReal (Real.exp (∑ a, ((line y a ⬝ᵥ line y a - line y a ⬝ᵥ (K *ᵥ line y a)) / 2 + line y a ⬝ᵥ line p a))) ∂gauss (n × r) =
      ENNReal.ofReal (√((K.det)⁻¹) ^ Fintype.card n * Real.exp ((∑ a, line p a ⬝ᵥ (K⁻¹ *ᵥ line p a)) / 2)) *
        ∫⁻ x, g (((1 : Matrix n n ℝ) ⊗ₖ K⁻¹) *ᵥ p + ((1 : Matrix n n ℝ) ⊗ₖ R) *ᵥ x) ∂gauss (n × r) := by
  obtain ⟨S, R, e1, e2, e3, e4, e5⟩ := posdef_factor hK
  refine ⟨R, e4, fun {g} mg => ?_⟩
  have h : ((1 : Matrix n n ℝ) ⊗ₖ S) * ((1 : Matrix n n ℝ) ⊗ₖ R) = 1 := by
    rw [← mul_kronecker_mul, e2, Matrix.one_mul, one_kronecker_one]
  set m : n × r → ℝ := ((1 : Matrix n n ℝ) ⊗ₖ K⁻¹) *ᵥ p with hm
  have Ks : Kᵀ = K := by rw [e1, transpose_mul, transpose_transpose]
  have Ki : K * K⁻¹ = 1 := mul_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  have a := gauss_shift h m mg
  -- the exponents agree up to a constant
  have ex (y : n × r → ℝ) : (y ⬝ᵥ y - (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m)) ⬝ᵥ (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m))) / 2 =
      ∑ a, ((line y a ⬝ᵥ line y a - line y a ⬝ᵥ (K *ᵥ line y a)) / 2 + line y a ⬝ᵥ line p a) + -((∑ a, line p a ⬝ᵥ (K⁻¹ *ᵥ line p a)) / 2) := by
    rw [line_dot, line_dot, ← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [line_mul, line_sub, hm, line_mul]
    set u := line y a
    set v := line p a
    have q (z : r → ℝ) : (S *ᵥ z) ⬝ᵥ (S *ᵥ z) = z ⬝ᵥ (K *ᵥ z) := by
      rw [e1, ← mulVec_mulVec, dotProduct_mulVec z, vecMul_transpose]
    rw [q, mulVec_sub, mulVec_mulVec, Ki, one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    have c : (K⁻¹ *ᵥ v) ⬝ᵥ (K *ᵥ u) = v ⬝ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose, Ks, mulVec_mulVec, Ki, one_mulVec]
    rw [c, dotProduct_comm (K⁻¹ *ᵥ v) v, dotProduct_comm v u]
    ring
  have dd : |((1 : Matrix n n ℝ) ⊗ₖ R).det| = √((K.det)⁻¹) ^ Fintype.card n := by
    rw [det_kronecker, det_one, one_pow, one_mul, abs_pow, ← e5, Real.sqrt_sq_eq_abs]
  set c : ℝ := (∑ a, line p a ⬝ᵥ (K⁻¹ *ᵥ line p a)) / 2 with hc
  have b (y : n × r → ℝ) : ENNReal.ofReal (Real.exp (∑ a, ((line y a ⬝ᵥ line y a - line y a ⬝ᵥ (K *ᵥ line y a)) / 2 + line y a ⬝ᵥ line p a))) =
      ENNReal.ofReal (Real.exp c) * ENNReal.ofReal (Real.exp ((y ⬝ᵥ y - (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m)) ⬝ᵥ (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m))) / 2)) := by
    rw [ex, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  have cS : Continuous fun y : n × r → ℝ => ((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m) := (Continuous.matrix_mulVec continuous_const continuous_id).comp (continuous_id.sub continuous_const)
  have mq : Measurable fun y : n × r → ℝ => g y * ENNReal.ofReal (Real.exp ((y ⬝ᵥ y - (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m)) ⬝ᵥ (((1 : Matrix n n ℝ) ⊗ₖ S) *ᵥ (y - m))) / 2)) :=
    mg.mul (((continuous_id.dotProduct continuous_id).sub (cS.dotProduct cS)).div_const 2).rexp.measurable.ennreal_ofReal
  simp only [b, mul_left_comm _ (ENNReal.ofReal (Real.exp c))]
  rw [lintegral_const_mul _ mq, a, dd, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm (Real.exp c)]

/-- **The Gaussian integral of a quadratic exponent.** -/
theorem gauss_quad {K : Mat r} (hK : K.PosDef) (p : n × r → ℝ) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (∑ a, ((line y a ⬝ᵥ line y a - line y a ⬝ᵥ (K *ᵥ line y a)) / 2 + line y a ⬝ᵥ line p a))) ∂gauss (n × r) =
      ENNReal.ofReal (√((K.det)⁻¹) ^ Fintype.card n * Real.exp ((∑ a, line p a ⬝ᵥ (K⁻¹ *ᵥ line p a)) / 2)) := by
  obtain ⟨R, -, h⟩ := gauss_weight hK p
  have a := h (g := fun _ => 1) measurable_const
  simpa using a
end Projection.Gibbs
#print axioms Projection.Gibbs.gauss_weight
#print axioms Projection.Gibbs.gauss_quad
