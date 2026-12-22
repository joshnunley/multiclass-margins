import Cut
/-! The nearest point displacement cannot be improved by much: at each date the sum of the mean
square and a multiple of the residual is minimal up to the rare wall crossings. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- When the segment does not bend, extending the displacement keeps an inward normal. -/
theorem turn (t : ℝ) {β : ℝ} (h0 : 0 ≤ β) {l : Fin (r + 1)} {b w w' y : Ev r} (hy : y ∈ Δ.cone l t) (h : Δ.Same t l (b + w') (far β b w w')) :
    0 ≤ ⟪Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w')), y - Δ.near t l (b + w)⟫ := by
  have hb : 0 < 1 + β := by linarith
  have q0 : 0 ≤ (1 + β)⁻¹ := by positivity
  have q1 : (1 + β)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have e : b + w = (1 - (1 + β)⁻¹) • (b + w') + (1 + β)⁻¹ • far β b w w' := by
    have h2 : far β b w w' = (b + w') + (1 + β) • (w - w') := by unfold far; module
    rw [h2, smul_add (1 + β)⁻¹ (b + w'), smul_smul, inv_mul_cancel₀ hb.ne', one_smul]; module
  have hp := Δ.push_segment h q0 q1
  rw [← e] at hp
  have hu : Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w')) = Δ.push t l (far β b w w') := by
    have h3 : (1 + β) • Δ.push t l (b + w) = β • Δ.push t l (b + w') + Δ.push t l (far β b w w') := by
      rw [hp, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hb.ne', one_smul, mul_sub, mul_one, mul_inv_cancel₀ hb.ne', add_sub_cancel_left]
    calc _ = (1 + β) • Δ.push t l (b + w) - β • Δ.push t l (b + w') := by module
      _ = _ := by rw [h3, add_sub_cancel_left]
  rw [hu]
  refine Δ.push_pair hy fun j hj hw => ?_
  have hs := Δ.wall_segment h q0 q1 j
  rw [← e] at hs
  rw [hs]
  rcases h j hj with ⟨a1, a2⟩ | ⟨-, a2⟩
  · exact add_nonneg (mul_nonneg (by linarith) a1) (mul_nonneg q0 a2)
  · linarith

/-- The gain from moving a feasible displacement, for two completions of one past. -/
theorem turn_low (t : ℝ) {β : ℝ} (h0 : 0 ≤ β) {l : Fin (r + 1)} {b w w' e : Ev r} (hy : Δ.near t l (b + w) + e ∈ Δ.cone l t) :
    -(β ^ 2 * kink Δ t β l (b, (w, w'))) ≤ ‖e‖ ^ 2 + 2 * ⟪e, Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w'))⟫ := by
  classical
  unfold kink
  split_ifs with h
  · have h1 := turn Δ t h0 hy h
    rw [add_sub_cancel_left, real_inner_comm] at h1
    simp only [mul_zero, neg_zero]
    positivity
  · have h1 : 0 ≤ ⟪Δ.push t l (b + w), Δ.near t l (b + w) + e - Δ.near t l (b + w)⟫ := Δ.push_pair hy fun j _ hw => hw.le
    rw [add_sub_cancel_left, real_inner_comm] at h1
    have h2 := Δ.push_lip (t := t) (l := l) (b + w) (b + w')
    rw [add_sub_add_left_eq_sub] at h2
    have h3 := abs_real_inner_le_norm e (Δ.push t l (b + w) - Δ.push t l (b + w'))
    have h4 := (abs_le.mp h3).1
    rw [inner_add_right, real_inner_smul_right]
    have h5 : ‖e‖ * ‖Δ.push t l (b + w) - Δ.push t l (b + w')‖ ≤ ‖e‖ * ‖w - w'‖ := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    have h6 : β * (-(‖e‖ * ‖w - w'‖)) ≤ β * ⟪e, Δ.push t l (b + w) - Δ.push t l (b + w')⟫ := mul_le_mul_of_nonneg_left (by linarith) h0
    nlinarith [sq_nonneg (‖e‖ - β * ‖w - w'‖)]

/-- On one cell the displacement varies as much as its correlation. -/
theorem cell_low (t : ℝ) (l : Fin (r + 1)) (b w w' : Ev r) :
    -⟪Δ.push t l (b + w) - Δ.push t l (b + w'), w - w'⟫ - kink Δ t 0 l (b, (w, w')) ≤ ‖Δ.push t l (b + w) - Δ.push t l (b + w')‖ ^ 2 := by
  classical
  have e : far 0 b w w' = b + w := by simp [far]
  unfold kink
  simp only
  rw [e]
  split_ifs with h
  · have h1 := Δ.cell_orth h
    have h2 : Δ.near t l (b + w') - Δ.near t l (b + w) = -((w - w') + (Δ.push t l (b + w) - Δ.push t l (b + w'))) := by
      simp only [Simplex.near]; abel
    rw [h2, ← neg_sub (Δ.push t l (b + w)), inner_neg_neg, inner_add_right, real_inner_self_eq_norm_sq] at h1
    linarith
  · have h2 := Δ.push_lip (t := t) (l := l) (b + w) (b + w')
    rw [add_sub_add_left_eq_sub] at h2
    have h3 := (abs_le.mp (abs_real_inner_le_norm (Δ.push t l (b + w) - Δ.push t l (b + w')) (w - w'))).1
    nlinarith [norm_nonneg (w - w'), norm_nonneg (Δ.push t l (b + w) - Δ.push t l (b + w')), sq_nonneg ‖Δ.push t l (b + w) - Δ.push t l (b + w')‖]

section Slice
variable {S Q : Mt r}

theorem push_sum_L (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) (t : ℝ) (l : Fin (r + 1)) :
    MemLp (fun p : Ev r × Ev r => Δ.push t l (p.1 + p.2)) 2 ((gau S).prod (gau Q)) := by
  have h1 := (push_tame Δ t l).memLp
  rw [← sum_law hS hQ h] at h1
  exact h1.comp_of_map (by fun_prop)

theorem guess_L (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) (t : ℝ) (l : Fin (r + 1)) :
    MemLp (guess Δ Q t l) 2 (gau S) := by
  have h1 := push_sum_L Δ hS hQ h t l
  refine (memLp_two_iff_integrable_sq_norm (guess_meas Δ Q t l).aestronglyMeasurable).mpr ?_
  refine h1.integrable_norm_pow'.integral_prod_left.mono' ((guess_meas Δ Q t l).norm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun b => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h2 := push_slice Δ Q t l b
  have h3 := norm_integral_le_integral_norm (μ := gau Q) (fun w => Δ.push t l (b + w))
  refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans ?_
  exact sq_mean_le (h2.integrable one_le_two).norm h2.integrable_norm_pow'

/-- **The residual of the nearest point displacement**, from below. -/
theorem guess_low (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) (t : ℝ) (l : Fin (r + 1)) :
    -(∫ z, ⟪Δ.push t l z, act Q z⟫ ∂(stdGaussian (Ev r))) - 2⁻¹ * ∫ p, kink Δ t 0 l p ∂((gau S).prod ((gau Q).prod (gau Q))) ≤
      ∫ p : Ev r × Ev r, ‖Δ.push t l (p.1 + p.2) - guess Δ Q t l p.1‖ ^ 2 ∂((gau S).prod (gau Q)) := by
  have hL := push_sum_L Δ hS hQ h t l
  have hD : MemLp (fun p : Ev r × Ev r => Δ.push t l (p.1 + p.2) - guess Δ Q t l p.1) 2 ((gau S).prod (gau Q)) :=
    hL.sub ((guess_L Δ hS hQ h t l).comp_fst _)
  obtain ⟨j1, j2⟩ := future_corr hS hQ h (push_tame Δ t l).memLp
  have j3 := kink_int Δ (S := S) (Q := Q) t 0 l
  rw [← j2, integral_prod _ j1, integral_prod _ j3, integral_prod _ hD.integrable_norm_pow', ← integral_const_mul, ← integral_neg]
  have i1 := j1.integral_prod_left.neg
  have i2 := j3.integral_prod_left.const_mul 2⁻¹
  refine le_trans (le_of_eq (integral_sub i1 i2).symm) ?_
  refine integral_mono_ae (i1.sub i2) hD.integrable_norm_pow'.integral_prod_left ?_
  filter_upwards [j3.prod_right_ae] with b hb
  have hX := push_slice Δ Q t l b
  have hW := gau_L Q
  have hw0 : ∫ w : Ev r, w ∂(gau Q) = 0 := integral_id_multivariateGaussian
  show -(∫ w, ⟪Δ.push t l (b + w), w⟫ ∂(gau Q)) - 2⁻¹ * ∫ w, kink Δ t 0 l (b, w) ∂((gau Q).prod (gau Q)) ≤
    ∫ w, ‖Δ.push t l (b + w) - ∫ w', Δ.push t l (b + w') ∂(gau Q)‖ ^ 2 ∂(gau Q)
  rw [var_double hX]
  have k1 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (b + p.1), p.1⟫) ((gau Q).prod (gau Q)) := ip_int (hX.comp_fst _) (hW.comp_fst _)
  have k2 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (b + p.2), p.2⟫) ((gau Q).prod (gau Q)) := ip_int (hX.comp_snd _) (hW.comp_snd _)
  have k3 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (b + p.1), p.2⟫) ((gau Q).prod (gau Q)) := ip_int (hX.comp_fst _) (hW.comp_snd _)
  have k4 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (b + p.2), p.1⟫) ((gau Q).prod (gau Q)) := ip_int (hX.comp_snd _) (hW.comp_fst _)
  have hd : MemLp (fun p : Ev r × Ev r => Δ.push t l (b + p.1) - Δ.push t l (b + p.2)) 2 ((gau Q).prod (gau Q)) := (hX.comp_fst _).sub (hX.comp_snd _)
  have m1 : ∫ p : Ev r × Ev r, (((⟪Δ.push t l (b + p.1), p.2⟫ + ⟪Δ.push t l (b + p.2), p.1⟫) - (⟪Δ.push t l (b + p.1), p.1⟫ + ⟪Δ.push t l (b + p.2), p.2⟫)) - kink Δ t 0 l (b, p))
      ∂((gau Q).prod (gau Q)) ≤ ∫ p : Ev r × Ev r, ‖Δ.push t l (b + p.1) - Δ.push t l (b + p.2)‖ ^ 2 ∂((gau Q).prod (gau Q)) := by
    refine integral_mono (((k3.add k4).sub (k1.add k2)).sub hb) hd.integrable_norm_pow' fun p => le_trans (le_of_eq ?_) (cell_low Δ t l b p.1 p.2)
    simp only
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have a3 : ∫ p : Ev r × Ev r, ⟪Δ.push t l (b + p.1), p.2⟫ ∂((gau Q).prod (gau Q)) = 0 := by
    rw [integral_prod _ k3]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), hw0, inner_zero_right, integral_zero]
  have a4 : ∫ p : Ev r × Ev r, ⟪Δ.push t l (b + p.2), p.1⟫ ∂((gau Q).prod (gau Q)) = 0 := by
    rw [integral_prod_symm _ k4]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), hw0, inner_zero_right, integral_zero]
  have m2 := integral_sub ((k3.add k4).sub (k1.add k2)) hb
  have m3 := integral_sub (k3.add k4) (k1.add k2)
  simp only [Pi.add_apply, Pi.sub_apply] at m2 m3
  rw [m2, m3, integral_add k3 k4, integral_add k1 k2, a3, a4, integral_fun_fst (fun a => ⟪Δ.push t l (b + a), a⟫), integral_fun_snd (fun a => ⟪Δ.push t l (b + a), a⟫)] at m1
  simp only [probReal_univ, one_smul] at m1
  linarith
end Slice

end Multi
#print axioms Multi.guess_low
