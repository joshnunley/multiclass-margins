import Pursuit.Perturb
/-! The best terminal push, and the last step at low temperature. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Gain of a push `C v` at its price. -/
def gain (C : Mt r) (H : Joint Θ r → ℝ) (w : Joint Θ r) (v : Ev r) : ℝ :=
  H (w + toLp 2 (0, act C v)) - ⟪v, act C v⟫ / 2

/-- The best gain. -/
def push (C : Mt r) (H : Joint Θ r → ℝ) (w : Joint Θ r) : ℝ := ⨆ v, gain C H w v

variable {C : Mt r} {H : Joint Θ r → ℝ} {L B : ℝ}

theorem shift_eq (θ : Θ) (x z : Ev r) : (toLp 2 (θ, x) : Joint Θ r) + toLp 2 (0, z) = toLp 2 (θ, x + z) := by
  rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero]

theorem gain_le (hC : C.PosSemidef) (hH : BL L B H) (w : Joint Θ r) (v : Ev r) : gain C H w v ≤ B := by
  have h1 := (abs_le.mp (hH.bdd (w + toLp 2 (0, act C v)))).2
  have h2 := act_nonneg hC v
  unfold gain; linarith

theorem gain_bdd (hC : C.PosSemidef) (hH : BL L B H) (w : Joint Θ r) : BddAbove (range (gain C H w)) :=
  ⟨B, by rintro _ ⟨v, rfl⟩; exact gain_le hC hH w v⟩

theorem le_push (hC : C.PosSemidef) (hH : BL L B H) (w : Joint Θ r) (v : Ev r) : gain C H w v ≤ push C H w :=
  le_ciSup (gain_bdd hC hH w) v

theorem push_BL (hC : C.PosSemidef) (hH : BL L B H) : BL L B (push C H) where
  lip x y := ciSup_le fun v => by
    have h1 := hH.lip (x + toLp 2 (0, act C v)) (y + toLp 2 (0, act C v))
    rw [dist_add_right] at h1
    have h2 := le_push hC hH y v
    unfold gain at h2 ⊢; linarith
  bdd x := by
    have h1 := le_push hC hH x 0
    have h2 : gain C H x 0 = H x := by
      simp [gain, show (toLp 2 ((0:Θ), (0:Ev r)) : Joint Θ r) = 0 from rfl]
    rw [h2] at h1
    rw [abs_le]
    exact ⟨((abs_le.mp (hH.bdd x)).1).trans h1, ciSup_le fun v => gain_le hC hH x v⟩

/-- **The last step at low temperature.** Noise of covariance `Cx / β` with
mass `β` gains at most the best push, up to a small error. -/
theorem last_step {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hη1 : η ≤ 1) (hC : C.PosDef) {Cx : Mt r} (hCx : Cx.PosDef) (hle : Cx ≤ C)
    (hH : BL L B H) (θ : Θ) (y : Ev r) :
    lm β (gau (β⁻¹ • Cx)) (fun g => H (toLp 2 (θ, y + g))) ≤ push C H (toLp 2 (θ, y)) +
      (2 * B * η + β⁻¹ * (r * Real.log (√(η⁻¹)))) := by
  set κ := CFC.sqrt (β⁻¹ • Cx) with hκ
  have hpd : (β⁻¹ • Cx).PosDef := hCx.smul (inv_pos.mpr hβ)
  have hκκ : κ * κ = β⁻¹ • Cx := CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr hpd.posSemidef)
  have hκh : κ.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).1
  have hB : 0 ≤ B := hH.nonneg (toLp 2 (θ, y))
  have hg : gau (β⁻¹ • Cx) = (stdGaussian (Ev r)).map (act κ) := by
    rw [gau, multivariateGaussian]; congr 1; funext x; rw [zero_add]
  have hκm : Measurable (act κ) := (act κ).continuous.measurable
  set P := push C H (toLp 2 (θ, y)) with hP
  have hf := hH.section θ
  -- comparison of prices
  have hprice (ξ : Ev r) : ⟪C⁻¹ |> fun M => act M (act κ ξ), act κ ξ⟫ ≤ β⁻¹ * ‖ξ‖ ^ 2 := by
    have h1 := Matrix.le_iff.mp (Scale.inv_mono hCx hle)
    have h2 := act_nonneg h1 (act κ ξ)
    have h3 : act (Cx⁻¹ - C⁻¹) (act κ ξ) = act Cx⁻¹ (act κ ξ) - act C⁻¹ (act κ ξ) := by rw [act, map_sub]; rfl
    rw [h3, inner_sub_right] at h2
    have hdet : IsUnit Cx.det := (Matrix.isUnit_iff_isUnit_det _).mp hCx.isUnit
    have h4 : κ * Cx⁻¹ * κ = β⁻¹ • 1 := by
      have a1 : Cx = β • (κ * κ) := by rw [hκκ, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
      have a2 : IsUnit κ.det := by
        have : IsUnit (κ * κ).det := by rw [hκκ]; exact (Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit
        rw [det_mul] at this
        exact isUnit_of_mul_isUnit_left this
      have a3 : Cx⁻¹ = β⁻¹ • (κ⁻¹ * κ⁻¹) := by
        apply inv_eq_right_inv
        conv_lhs => rw [a1]
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul, Matrix.mul_assoc,
          ← Matrix.mul_assoc κ κ⁻¹, mul_nonsing_inv _ a2, Matrix.one_mul, mul_nonsing_inv _ a2]
      rw [a3, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ a2, Matrix.one_mul,
        nonsing_inv_mul _ a2]
    have h5 : ⟪act κ ξ, act Cx⁻¹ (act κ ξ)⟫ = β⁻¹ * ‖ξ‖ ^ 2 := by
      rw [act_symm hκh, ← act_mul, ← act_mul, h4, ← real_inner_self_eq_norm_sq, ← inner_smul_right]
      congr 1
      rw [act, map_smul, map_one]; rfl
    show ⟪act C⁻¹ (act κ ξ), act κ ξ⟫ ≤ _
    rw [real_inner_comm]; linarith
  have hpt (ξ : Ev r) : H (toLp 2 (θ, y + act κ ξ)) ≤ P + β⁻¹ * ‖ξ‖ ^ 2 / 2 := by
    have h1 := le_push hC.posSemidef hH (toLp 2 (θ, y)) (act C⁻¹ (act κ ξ))
    have h2 : act C (act C⁻¹ (act κ ξ)) = act κ ξ := by
      rw [← act_mul, mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit), act, map_one]; rfl
    rw [gain, h2, shift_eq] at h1
    have := hprice ξ
    simp only at this
    linarith
  have hPl : -B ≤ P := (abs_le.mp ((push_BL hC.posSemidef hH).bdd _)).1
  have hexp (ξ : Ev r) : β * H (toLp 2 (θ, y + act κ ξ)) ≤ β * P + 2 * B * β * η + (1 - η) * ‖ξ‖ ^ 2 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left (hpt ξ) hβ.le
    have h2 : β * (P + β⁻¹ * ‖ξ‖ ^ 2 / 2) = β * P + ‖ξ‖ ^ 2 / 2 := by field_simp
    rw [h2] at h1
    have h3 : β * H (toLp 2 (θ, y + act κ ξ)) ≤ β * P + 2 * B * β := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp (hH.bdd (toLp 2 (θ, y + act κ ξ)))).2 hβ.le
      have := mul_le_mul_of_nonneg_left hPl hβ.le
      linarith
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hη1)
    have h5 := mul_le_mul_of_nonneg_left h3 hη.le
    linarith
  have hu : Bdd fun ξ => H (toLp 2 (θ, y + act κ ξ)) := ⟨(hf.bdd_shift y).1.comp hκm, B, fun _ => hH.bdd _⟩
  have e1 : ∫ g, Real.exp (β * H (toLp 2 (θ, y + g))) ∂((stdGaussian (Ev r)).map (act κ)) =
      ∫ ξ, Real.exp (β * H (toLp 2 (θ, y + act κ ξ))) ∂(stdGaussian (Ev r)) :=
    integral_map (f := fun g => Real.exp (β * H (toLp 2 (θ, y + g)))) hκm.aemeasurable
      ((hf.bdd_shift y).exp β).1.aestronglyMeasurable
  have hs : 1 - η < 1 := by linarith
  have h6 : ∫ ξ, Real.exp (β * H (toLp 2 (θ, y + act κ ξ))) ∂(stdGaussian (Ev r)) ≤
      Real.exp (β * P + 2 * B * β * η) * (√(η⁻¹)) ^ r := by
    have h7 := gauss_sq (r := r) hs
    rw [sub_sub_cancel] at h7
    rw [← h7, ← integral_const_mul]
    refine integral_mono (hu.exp β).int ((gauss_sq_int hs).const_mul _) fun ξ => ?_
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (hexp ξ)
  have hq : 0 < √(η⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr hη)
  have h8 := Real.log_le_log (exp_int_pos hu) h6
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hq r).ne', Real.log_exp, Real.log_pow] at h8
  rw [lm, if_neg hβ.ne', hg, e1]
  refine (mul_le_mul_of_nonneg_left h8 (inv_nonneg.mpr hβ.le)).trans (le_of_eq ?_)
  field_simp
  ring
end Projection.Law
#print axioms Projection.Law.last_step
#print axioms Projection.Law.push_BL
