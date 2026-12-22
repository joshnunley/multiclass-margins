import Pursuit.FrameField
/-! **One more coordinate on a frame.** A frame with one more row, made from a frame, a vector and a
matrix near the identity. The overlaps of two such frames are those of the smaller frames up to a
change of order `1 / N`, which is computed to first order. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r]

/-- Square roots near the identity, before and after a change by `X`. -/
theorem half_step {A B X : Mat r} {η : ℝ} (h : B * B = A * A + X) (ha : ‖A - 1‖ ≤ η) (hb : ‖B - 1‖ ≤ η) (hη : η ≤ 1 / 4) :
    ‖B - A‖ ≤ ‖X‖ ∧ ‖(B - A) - (1 / 2 : ℝ) • X‖ ≤ 2 * η * ‖X‖ := by
  have η0 : 0 ≤ η := (norm_nonneg _).trans ha
  set D := B - A with hD
  have d1 : ‖D‖ ≤ 2 * η := by
    have : D = (B - 1) - (A - 1) := by rw [hD]; abel
    rw [this]; exact (norm_sub_le _ _).trans (by linarith)
  have e : (2 : ℝ) • D - X = -((A - 1) * D + D * (A - 1) + D * D) := by
    have hB : B = A + D := by rw [hD]; abel
    have hX : X = A * D + D * A + D * D := by
      have : X = B * B - A * A := by rw [h]; abel
      rw [this, hB]; noncomm_ring
    rw [hX, two_smul]; noncomm_ring
  have b1 : ‖(A - 1) * D‖ ≤ η * ‖D‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have b2 : ‖D * (A - 1)‖ ≤ η * ‖D‖ := (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans (le_of_eq (mul_comm _ _)))
  have b3 : ‖D * D‖ ≤ 2 * η * ‖D‖ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right d1 (norm_nonneg _))
  have b : ‖(2 : ℝ) • D - X‖ ≤ 4 * η * ‖D‖ := by
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans (le_of_eq (by ring)))
  have n2 : ‖(2 : ℝ) • D‖ = 2 * ‖D‖ := by rw [norm_smul, Real.norm_ofNat]
  have t := norm_sub_norm_le ((2 : ℝ) • D) X
  rw [n2] at t
  have dX : ‖D‖ ≤ ‖X‖ := by nlinarith [norm_nonneg D]
  refine ⟨dX, ?_⟩
  have q : D - (1 / 2 : ℝ) • X = (1 / 2 : ℝ) • ((2 : ℝ) • D - X) := by rw [smul_sub, smul_smul]; norm_num
  rw [q, norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left dX η0]

/-- An inverse near the identity. -/
theorem inv_near {B : Mat r} {η : ℝ} (u : B * B⁻¹ = 1) (hb : ‖B - 1‖ ≤ η) (hη : η ≤ 1 / 4) : ‖B⁻¹‖ ≤ 2 ∧ ‖B⁻¹ - 1‖ ≤ 2 * η := by
  have η0 : 0 ≤ η := (norm_nonneg _).trans hb
  have e : B⁻¹ - 1 = -((B - 1) * B⁻¹) := by rw [Matrix.sub_mul, u, Matrix.one_mul]; abel
  have a : ‖B⁻¹ - 1‖ ≤ η * ‖B⁻¹‖ := by rw [e, norm_neg]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  have o : ‖(1 : Mat r)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty r with h | h
    · rw [Subsingleton.elim (1 : Mat r) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  have t : ‖B⁻¹‖ ≤ ‖B⁻¹ - 1‖ + 1 := by
    have := norm_add_le (B⁻¹ - 1) 1
    rw [sub_add_cancel] at this; linarith
  have n : ‖B⁻¹‖ ≤ 2 := by nlinarith [norm_nonneg B⁻¹]
  exact ⟨n, a.trans (by nlinarith)⟩

/-- The factor in front of the smaller frame. -/
theorem factor_near {A B X : Mat r} {η : ℝ} (h : B * B = A * A + X) (u : B * B⁻¹ = 1) (ha : ‖A - 1‖ ≤ η) (hb : ‖B - 1‖ ≤ η) (hη : η ≤ 1 / 4) :
    ‖A * B⁻¹ - (1 - (1 / 2 : ℝ) • X)‖ ≤ 4 * η * ‖X‖ := by
  obtain ⟨d1, d2⟩ := half_step h ha hb hη
  obtain ⟨-, i2⟩ := inv_near u hb hη
  have e : A * B⁻¹ - (1 - (1 / 2 : ℝ) • X) = -((B - A) * (B⁻¹ - 1) + ((B - A) - (1 / 2 : ℝ) • X)) := by
    have : A * B⁻¹ = 1 - (B - A) * B⁻¹ := by rw [Matrix.sub_mul, u]; abel
    rw [this, Matrix.mul_sub, Matrix.mul_one]; abel
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul d1 i2 (norm_nonneg _) (norm_nonneg _))) d2).trans (le_of_eq (by ring)))

/-- **The change of the overlap.** -/
theorem overlap_near {P P' X X' Rr : Mat r} {η x : ℝ} (hP : ‖P - (1 - (1 / 2 : ℝ) • X)‖ ≤ 4 * η * x) (hP' : ‖P' - (1 - (1 / 2 : ℝ) • X')‖ ≤ 4 * η * x) (hX : ‖X‖ ≤ x) (hX' : ‖X'‖ ≤ x) (sX : Xᵀ = X)
    (hR : ‖Rr‖ ≤ 1) (hx : x ≤ η) (hη : η ≤ 1 / 4) : ‖Pᵀ * Rr * P' - (Rr - (1 / 2 : ℝ) • (X * Rr) - (1 / 2 : ℝ) • (Rr * X'))‖ ≤ 21 * η * x := by
  have x0 : 0 ≤ x := (norm_nonneg _).trans hX
  have η0 : 0 ≤ η := x0.trans hx
  set e := P - (1 - (1 / 2 : ℝ) • X) with he
  set e' := P' - (1 - (1 / 2 : ℝ) • X') with he'
  have o : ‖(1 : Mat r)‖ ≤ 1 := by
    rcases isEmpty_or_nonempty r with h | h
    · rw [Subsingleton.elim (1 : Mat r) 0, norm_zero]; exact zero_le_one
    · exact norm_one.le
  have hx2 {Z : Mat r} (hZ : ‖Z‖ ≤ x) : ‖(1 / 2 : ℝ) • Z‖ ≤ x / 2 := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have t (Z : Mat r) : ‖Zᵀ‖ = ‖Z‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have one {Z : Mat r} (hZ : ‖Z‖ ≤ x) : ‖1 - (1 / 2 : ℝ) • Z‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hx2 hZ])
  have eP : Pᵀ = 1 - (1 / 2 : ℝ) • X + eᵀ := by
    have : P = 1 - (1 / 2 : ℝ) • X + e := by rw [he]; abel
    conv_lhs => rw [this]
    rw [transpose_add, transpose_sub, transpose_one, transpose_smul, sX]
  have eP' : P' = 1 - (1 / 2 : ℝ) • X' + e' := by rw [he']; abel
  have ex : Pᵀ * Rr * P' - (Rr - (1 / 2 : ℝ) • (X * Rr) - (1 / 2 : ℝ) • (Rr * X')) =
      ((1 / 2 : ℝ) • X) * Rr * ((1 / 2 : ℝ) • X') + eᵀ * Rr * (1 - (1 / 2 : ℝ) • X') + (1 - (1 / 2 : ℝ) • X) * Rr * e' + eᵀ * Rr * e' := by
    have h1 : (1 / 2 : ℝ) • (X * Rr) = ((1 / 2 : ℝ) • X) * Rr := (Matrix.smul_mul _ _ _).symm
    have h2 : (1 / 2 : ℝ) • (Rr * X') = Rr * ((1 / 2 : ℝ) • X') := (Matrix.mul_smul _ _ _).symm
    rw [eP, eP', h1, h2]
    generalize (1 / 2 : ℝ) • X = F
    generalize (1 / 2 : ℝ) • X' = F'
    noncomm_ring
  have m3 {F G : Mat r} {a b : ℝ} (hF : ‖F‖ ≤ a) (hG : ‖G‖ ≤ b) (a0 : 0 ≤ a) : ‖F * Rr * G‖ ≤ a * b := by
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ((mul_le_mul hF hR (norm_nonneg _) a0).trans (mul_one a).le)) hG (norm_nonneg _) a0)
  have k0 : 0 ≤ 4 * η * x := by positivity
  rw [ex]
  have b1 := m3 (hx2 hX) (hx2 hX') (by linarith)
  have b2 := m3 ((t e).le.trans hP) (one hX') k0
  have b3 := m3 (one hX) hP' zero_le_two
  have b4 := m3 ((t e).le.trans hP) hP' k0
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3)) b4).trans ?_)
  have c1 : x / 2 * (x / 2) ≤ η * x := by nlinarith
  have c2 : 4 * η * x * (4 * η * x) ≤ 4 * η * x := by
    have : 4 * η * x ≤ 1 := by nlinarith
    exact mul_le_of_le_one_right k0 this
  nlinarith

/-- The product of two vectors, turned by matrices near the identity. -/
theorem outer_near {W W' Z : Mat r} {η ρ : ℝ} (hW : ‖W - 1‖ ≤ 2 * η) (hW' : ‖W' - 1‖ ≤ 2 * η) (hZ : ‖Z‖ ≤ ρ) (hη : η ≤ 1 / 4) : ‖Wᵀ * Z * W' - Z‖ ≤ 5 * η * ρ := by
  have η0 : 0 ≤ 2 * η := (norm_nonneg _).trans hW
  have ρ0 : 0 ≤ ρ := (norm_nonneg _).trans hZ
  have t : ‖(W - 1)ᵀ‖ = ‖W - 1‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have e : Wᵀ * Z * W' - Z = (W - 1)ᵀ * Z + Z * (W' - 1) + (W - 1)ᵀ * Z * (W' - 1) := by rw [transpose_sub, transpose_one]; noncomm_ring
  rw [e]
  have b1 : ‖(W - 1)ᵀ * Z‖ ≤ 2 * η * ρ := (norm_mul_le _ _).trans (mul_le_mul (t.le.trans hW) hZ (norm_nonneg _) η0)
  have b2 : ‖Z * (W' - 1)‖ ≤ ρ * (2 * η) := (norm_mul_le _ _).trans (mul_le_mul hZ hW' (norm_nonneg _) ρ0)
  have b3 : ‖(W - 1)ᵀ * Z * (W' - 1)‖ ≤ 2 * η * ρ * (2 * η) := (norm_mul_le _ _).trans (mul_le_mul b1 hW' (norm_nonneg _) (mul_nonneg η0 ρ0))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add b1 b2)) b3).trans ?_)
  nlinarith [mul_nonneg η0 ρ0]
end Projection.Gibbs
#print axioms Projection.Gibbs.factor_near
#print axioms Projection.Gibbs.overlap_near
#print axioms Projection.Gibbs.outer_near
