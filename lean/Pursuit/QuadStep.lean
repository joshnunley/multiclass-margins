import Pursuit.GaussQuad
import Pursuit.FieldCloud
/-! **One step of the recursion for a quadratic function of a Gaussian array.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- The quadratic form of a matrix, summed over rows. -/
def frm (D : Mat r) (w : n → r → ℝ) : ℝ := ∑ a, w a ⬝ᵥ (D *ᵥ w a)

theorem frm_nonneg {D : Mat r} (hD : 0 ≤ D) (w : n → r → ℝ) : 0 ≤ frm D w :=
  Finset.sum_nonneg fun a _ => by simpa using (nonneg_iff_posSemidef.mp hD).dotProduct_mulVec_nonneg (w a)

/-- **The matrices of one step.** -/
theorem step_mats {D₀ A : Mat r} {s : ℝ} (hs : 0 < s) (h0 : D₀.PosDef) :
    (D₀ + s • (A * Aᵀ)).PosDef ∧ (1 - s • (Aᵀ * (D₀ + s • (A * Aᵀ))⁻¹ * A)).PosDef ∧
      ((1 - s • (Aᵀ * (D₀ + s • (A * Aᵀ))⁻¹ * A)).det)⁻¹ = (D₀ + s • (A * Aᵀ)).det / D₀.det ∧
      (D₀ + s • (A * Aᵀ))⁻¹ + s • ((D₀ + s • (A * Aᵀ))⁻¹ * A * (1 - s • (Aᵀ * (D₀ + s • (A * Aᵀ))⁻¹ * A))⁻¹ * (Aᵀ * (D₀ + s • (A * Aᵀ))⁻¹)) = D₀⁻¹ := by
  set T : Mat r := s • (A * Aᵀ) with hT
  set D : Mat r := D₀ + T with hD
  have T0 : T.PosSemidef := by
    have := (posSemidef_conjTranspose_mul_self Aᵀ).smul hs.le
    rwa [conjTranspose_eq_transpose_of_trivial, transpose_transpose] at this
  have D1 : D.PosDef := h0.add_posSemidef T0
  have u0 : IsUnit D₀.det := isUnit_iff_ne_zero.mpr h0.det_pos.ne'
  have u1 : IsUnit D.det := isUnit_iff_ne_zero.mpr D1.det_pos.ne'
  have a1 : D₀⁻¹ * D₀ = 1 := nonsing_inv_mul _ u0
  have a2 : D₀ * D₀⁻¹ = 1 := mul_nonsing_inv _ u0
  have b1 : D⁻¹ * D = 1 := nonsing_inv_mul _ u1
  -- the inverse of the matrix of the exponent
  set W : Mat r := 1 + s • (Aᵀ * D₀⁻¹ * A) with hW
  have W1 : W.PosDef := by
    have p := h0.inv.posSemidef.conjTranspose_mul_mul_same A
    rw [conjTranspose_eq_transpose_of_trivial] at p
    exact PosDef.one.add_posSemidef (p.smul hs.le)
  set K : Mat r := 1 - s • (Aᵀ * D⁻¹ * A) with hK
  have key : D⁻¹ * T * D₀⁻¹ = D₀⁻¹ - D⁻¹ := by
    have : T = D - D₀ := by rw [hD]; abel
    rw [this, Matrix.mul_sub, b1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, a2, Matrix.mul_one]
  have KW : K * W = 1 := by
    have e : s • (Aᵀ * D⁻¹ * A) * (s • (Aᵀ * D₀⁻¹ * A)) = s • (Aᵀ * (D⁻¹ * T * D₀⁻¹) * A) := by
      rw [hT]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    rw [hK, hW, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, e, key, Matrix.mul_sub, Matrix.sub_mul, smul_sub]
    abel
  have Ki : K = W⁻¹ := (inv_eq_left_inv KW).symm
  have Kp : K.PosDef := Ki ▸ W1.inv
  have Wi : K⁻¹ = W := inv_eq_right_inv KW
  refine ⟨D1, Kp, ?_, ?_⟩
  · have e : (K.det)⁻¹ = W.det := by
      rw [← Wi, det_nonsing_inv, Ring.inverse_eq_inv]
    have f : W.det = (1 + T * D₀⁻¹).det := by
      have e1 : s • (Aᵀ * D₀⁻¹ * A) = (Aᵀ * D₀⁻¹) * (s • A) := by rw [Matrix.mul_smul]
      have e2 : T * D₀⁻¹ = (s • A) * (Aᵀ * D₀⁻¹) := by rw [hT]; simp only [Matrix.smul_mul, Matrix.mul_assoc]
      rw [hW, e1, e2, det_one_add_mul_comm]
    have g : (1 + T * D₀⁻¹) = D * D₀⁻¹ := by rw [hD, Matrix.add_mul, a2]
    rw [e, f, g, det_mul, det_nonsing_inv, Ring.inverse_eq_inv, div_eq_mul_inv]
  · rw [Wi]
    have e : s • (D⁻¹ * A * W * (Aᵀ * D⁻¹)) = D⁻¹ * (T + T * D₀⁻¹ * T) * D⁻¹ := by
      rw [hW, hT]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_one, smul_add]
    have f : D⁻¹ * (T + T * D₀⁻¹ * T) * D⁻¹ = D⁻¹ * T * D₀⁻¹ := by
      have g : T + T * D₀⁻¹ * T = T * D₀⁻¹ * D := by rw [hD, Matrix.mul_add, Matrix.mul_assoc T D₀⁻¹ D₀, a1, Matrix.mul_one]
      rw [g, Matrix.mul_assoc, Matrix.mul_assoc _ D, mul_nonsing_inv _ u1, Matrix.mul_one, ← Matrix.mul_assoc]
    rw [e, f, key]; abel

/-- **One step.** -/
theorem quad_step {D₀ A : Mat r} {s : ℝ} (hs : 0 < s) (h0 : D₀.PosDef) (C : ℝ) (w : n → r → ℝ) :
    Integrable (fun x : n × r → ℝ => Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2))) (gauss (n × r)) ∧
    up s (gauss (n × r)) (fun x => C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2) =
      C + Fintype.card n / 2 * ((Real.log (D₀ + s • (A * Aᵀ)).det - Real.log D₀.det) / s) + frm D₀⁻¹ w / 2 := by
  obtain ⟨D1, Kp, dt, id⟩ := step_mats (A := A) hs h0
  set D : Mat r := D₀ + s • (A * Aᵀ) with hD
  set K : Mat r := 1 - s • (Aᵀ * D⁻¹ * A) with hK
  have Ds : (D⁻¹)ᵀ = D⁻¹ := by
    have := D1.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  let p : n × r → ℝ := fun q => (s • (Aᵀ *ᵥ (D⁻¹ *ᵥ w q.1))) q.2
  have hp (a : n) : line p a = s • (Aᵀ *ᵥ (D⁻¹ *ᵥ w a)) := rfl
  -- the exponent
  have ex (x : n × r → ℝ) : s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2) =
      ∑ a, ((line x a ⬝ᵥ line x a - line x a ⬝ᵥ (K *ᵥ line x a)) / 2 + line x a ⬝ᵥ line p a) + (s * C + s * frm D⁻¹ w / 2) := by
    have one (a : n) : (w a + A *ᵥ line x a) ⬝ᵥ (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) = w a ⬝ᵥ (D⁻¹ *ᵥ w a) + 2 * (line x a ⬝ᵥ (Aᵀ *ᵥ (D⁻¹ *ᵥ w a))) + line x a ⬝ᵥ ((Aᵀ * D⁻¹ * A) *ᵥ line x a) := by
      set u := line x a
      set v := w a
      have h1 : (A *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ v) = u ⬝ᵥ (Aᵀ *ᵥ (D⁻¹ *ᵥ v)) := by rw [dotProduct_mulVec u, vecMul_transpose]
      have h2 : v ⬝ᵥ (D⁻¹ *ᵥ (A *ᵥ u)) = (A *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ v) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, Ds, dotProduct_comm]
      have h3 : (A *ᵥ u) ⬝ᵥ (D⁻¹ *ᵥ (A *ᵥ u)) = u ⬝ᵥ ((Aᵀ * D⁻¹ * A) *ᵥ u) := by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
      rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h2, h1, h3]; ring
    have two (a : n) : line x a ⬝ᵥ (K *ᵥ line x a) = line x a ⬝ᵥ line x a - s * (line x a ⬝ᵥ ((Aᵀ * D⁻¹ * A) *ᵥ line x a)) := by
      rw [hK, sub_mulVec, one_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    simp only [frm, one, two, hp, dotProduct_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, sub_sub_cancel]
    ring
  -- the constant
  have cs : ∑ a, line p a ⬝ᵥ (K⁻¹ *ᵥ line p a) = s * (frm D₀⁻¹ w - frm D⁻¹ w) := by
    rw [frm, frm, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    set v := w a
    have e : v ⬝ᵥ (D₀⁻¹ *ᵥ v) - v ⬝ᵥ (D⁻¹ *ᵥ v) = s * (v ⬝ᵥ ((D⁻¹ * A * K⁻¹ * (Aᵀ * D⁻¹)) *ᵥ v)) := by
      rw [← id, add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]; ring
    have f : (Aᵀ *ᵥ (D⁻¹ *ᵥ v)) ⬝ᵥ (K⁻¹ *ᵥ (Aᵀ *ᵥ (D⁻¹ *ᵥ v))) = v ⬝ᵥ ((D⁻¹ * A * K⁻¹ * (Aᵀ * D⁻¹)) *ᵥ v) := by
      have t : D⁻¹ * A = (Aᵀ * D⁻¹)ᵀ := by rw [transpose_mul, transpose_transpose, Ds]
      set M : Mat r := Aᵀ * D⁻¹ with hM
      rw [mulVec_mulVec v, ← hM, t, Matrix.mul_assoc, dotProduct_mulVec v, ← vecMul_vecMul, vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec]
    rw [hp, mulVec_smul, dotProduct_smul, smul_dotProduct, f, e]; simp only [smul_eq_mul]
  have q := gauss_quad Kp p
  rw [cs, dt] at q
  set c0 : ℝ := s * C + s * frm D⁻¹ w / 2 with hc0
  set v : ℝ := √(D.det / D₀.det) ^ Fintype.card n * Real.exp (s * (frm D₀⁻¹ w - frm D⁻¹ w) / 2) with hv
  have rat : 0 < D.det / D₀.det := div_pos D1.det_pos h0.det_pos
  have v0 : 0 < v := mul_pos (pow_pos (Real.sqrt_pos.mpr rat) _) (Real.exp_pos _)
  have cont : Continuous fun x : n × r → ℝ => s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2) := by
    have cl (a : n) : Continuous fun x : n × r → ℝ => w a + A *ᵥ line x a :=
      continuous_const.add (Continuous.matrix_mulVec continuous_const (continuous_pi fun γ => continuous_apply (a, γ)))
    exact continuous_const.mul (continuous_const.add ((continuous_finsetSum _ fun a _ => (cl a).dotProduct (Continuous.matrix_mulVec continuous_const (cl a))).div_const 2))
  have L : ∫⁻ x, ENNReal.ofReal (Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2))) ∂gauss (n × r) = ENNReal.ofReal (v * Real.exp c0) := by
    have m : Measurable fun x : n × r → ℝ => ENNReal.ofReal (Real.exp (∑ a, ((line x a ⬝ᵥ line x a - line x a ⬝ᵥ (K *ᵥ line x a)) / 2 + line x a ⬝ᵥ line p a))) := by
      have cl (a : n) : Continuous fun x : n × r → ℝ => line x a := continuous_pi fun γ => continuous_apply (a, γ)
      exact (continuous_finsetSum _ fun a _ => ((((cl a).dotProduct (cl a)).sub ((cl a).dotProduct (Continuous.matrix_mulVec continuous_const (cl a)))).div_const 2).add ((cl a).dotProduct continuous_const)).rexp.measurable.ennreal_ofReal
    simp only [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp only [Real.exp_add _ c0, ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [lintegral_mul_const _ m, q, ← ENNReal.ofReal_mul v0.le]
  have I : Integrable (fun x : n × r → ℝ => Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2))) (gauss (n × r)) := by
    refine ⟨cont.rexp.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le), L]
    exact ENNReal.ofReal_lt_top
  refine ⟨I, ?_⟩
  have Z : ∫ x, Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) = v * Real.exp c0 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) cont.rexp.measurable.aestronglyMeasurable, L, ENNReal.toReal_ofReal (mul_pos v0 (Real.exp_pos _)).le]
  have lg : Real.log (∫ x, Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r)) =
      Fintype.card n * ((Real.log D.det - Real.log D₀.det) / 2) + s * (frm D₀⁻¹ w - frm D⁻¹ w) / 2 + c0 := by
    rw [Z, Real.log_mul v0.ne' (Real.exp_pos _).ne', Real.log_exp, hv, Real.log_mul (pow_pos (Real.sqrt_pos.mpr rat) _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, Real.log_sqrt rat.le,
      Real.log_div D1.det_pos.ne' h0.det_pos.ne']
  change Real.log (∫ x, Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r)) / s = _
  rw [lg, hc0]
  field_simp
  ring
end Projection.Gibbs
#print axioms Projection.Gibbs.step_mats
#print axioms Projection.Gibbs.quad_step
