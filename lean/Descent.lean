import Frame

/-! Adapted from the Empty bands companion by the same author. Bounds on derivatives and the sparse
singular values are supplied as explicit hypotheses. -/
namespace Multi.Patch
open Matrix
noncomputable section
variable {d r : ℕ}

def energy (M : Mat d r) := (gram M).trace

theorem tangent_bound {Q : Mat d r} (h : Frame Q) (G : Mat d r)
    {c e : ℝ} (sparse : (c*e)^2 ≤ energy G)
    (removed : energy (Qᵀ * G) ≤ (c*e/2)^2) :
    (c/2*e)^2 ≤ energy (tangent Q G) := by
  have hi : energy (tangent Q G) + energy (Qᵀ * G) = energy G := by
    unfold energy
    rw [← Matrix.trace_add, tangent_gram h]
  linarith [sq_nonneg (c*e)]

/-- Taylor's bound with the second order normalization error and
a movement bound of twice the unnormalized step. -/
theorem descent {e et t M L energyH dist : ℝ}
    (ht : 0 ≤ t)
    (step : t * (M+4*L^2) ≤ 1)
    (energy_nonneg : 0 ≤ energyH)
    (movement : dist^2 ≤ 4*t^2*energyH)
    (taylor : et^2 / 2 ≤ e^2 / 2 - t*energyH +
      M*t^2*energyH/2 + L^2*dist^2/2) :
    et^2 ≤ e^2 - t*energyH := by
  have a := mul_le_mul_of_nonneg_left step (mul_nonneg ht energy_nonneg)
  have b := mul_le_mul_of_nonneg_left movement (sq_nonneg L)
  linarith

theorem contraction {e et t c energyH q : ℝ}
    (he : 0 ≤ e) (hq : 0 ≤ q) (ht : 0 ≤ t)
    (lower : (c/2*e)^2 ≤ energyH)
    (rate : 1-t*c^2/4 ≤ q^2) (desc : et^2 ≤ e^2 - t*energyH) :
    et ≤ q*e := by
  have bound : et^2 ≤ (q*e)^2 := by
    linarith [mul_le_mul_of_nonneg_left lower ht,
      mul_le_mul_of_nonneg_right rate (sq_nonneg e)]
  exact le_of_sq_le_sq bound (mul_nonneg hq he)

/-- Residual E and path length P. A local invariant ensures the next
estimate is used only before leaving the ball of validity. -/
theorem repair (E P : ℕ → ℝ) {b q C : ℝ} (hc : 0 ≤ C) (hq : 0 ≤ q) (hq1 : q < 1)
    (h0 : P 0 = 0) (nn : ∀ i, 0 ≤ E i)
    (fits : C*E 0 ≤ (1-q)*b)
    (update : ∀ i, P i ≤ b → E (i+1) ≤ q*E i ∧ P (i+1) ≤ P i+C*E i)
    (k : ℕ) : P k ≤ b ∧ E k ≤ q^k*E 0 ∧ (1-q)*P k + C*E k ≤ C*E 0 := by
  have inside (j : ℕ) (h : (1-q)*P j + C*E j ≤ C*E 0) : P j ≤ b := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hq1)
    linarith [mul_nonneg hc (nn j)]
  induction k with
  | zero =>
    have h : (1-q)*P 0 + C*E 0 ≤ C*E 0 := by simp [h0]
    exact ⟨inside 0 h,by simp,h⟩
  | succ k ih =>
    obtain ⟨step,mov⟩ := update k ih.1
    have h : (1-q)*P (k+1) + C*E (k+1) ≤ C*E 0 := by
      linarith [ih.2.2, mul_le_mul_of_nonneg_left step hc,
        mul_le_mul_of_nonneg_left mov (sub_nonneg.mpr hq1.le)]
    refine ⟨inside _ h,step.trans ?_,h⟩
    rw [pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left ih.2.1 hq

end
end Multi.Patch
#print axioms Multi.Patch.tangent_bound
#print axioms Multi.Patch.descent
#print axioms Multi.Patch.contraction
#print axioms Multi.Patch.repair
