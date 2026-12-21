import Normal
/-! Derivative energy and the loss from averaging two Jacobians.
In the first result E is the L² space of terminal vectors. In variance,
the vectors are random Jacobians in a real Hilbert space. -/
noncomputable section
open scoped RealInnerProductSpace
namespace Multi
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem stein {Z R v : E} {r c h t slope : ℝ} (hr : 0 < r)
    (normal : ⟪R,Z+R-t • v⟫=0)
    (ibp : ⟪R,Z⟫ = -(r*h)) (distance : ‖R‖^2=r*c)
    (derivative : 2*⟪R,v⟫=r*slope) : h=c-t*slope/2 := by
  rw [inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq,real_inner_smul_right] at normal
  apply mul_left_cancel₀ hr.ne'
  linarith [congrArg (t*·) derivative]

theorem variance {J J' avg : E}
    (same : ‖J'‖^2=‖J‖^2) (copies : ⟪J,J'⟫=‖avg‖^2) :
    ‖avg‖^2=‖J‖^2-‖J-J'‖^2/2 := by
  rw [norm_sub_sq_real,same,copies]
  ring

theorem saving {J J' avg : E} {r c h b L σ : ℝ}
    (same : ‖J'‖^2=‖J‖^2) (copies : ⟪J,J'⟫=‖avg‖^2)
    (density : ‖J‖^2 ≤ r*h+L*σ^2)
    (facet : 2*b*σ ≤ ‖J-J'‖^2)
    (enough : r*(h-c) ≤ b*σ/2) (small : L*σ^2 ≤ b*σ/2) :
    ‖avg‖^2 ≤ r*c := by
  rw [variance same copies]
  linarith

theorem smooth_scale {r c h b L a x slope : ℝ}
    (hx : 0 ≤ x) (ha : 0 ≤ a)
    (derivative : h=c-(-x)*slope/2)
    (large : r*slope ≤ b*a) (small : 2*L*(a*x) ≤ b) :
    r*(h-c) ≤ b*(a*x)/2 ∧ L*(a*x)^2 ≤ b*(a*x)/2 := by
  rw [derivative]
  constructor
  · linarith [mul_le_mul_of_nonneg_right large hx]
  · linarith [mul_le_mul_of_nonneg_right small (mul_nonneg ha hx)]

theorem wedge {h c : ℝ}
    (energy : 2*h=0*(1/3)+2*(1/6)+1*(1-1/3-1/6)) (atZero : h=c) :
    c=5/12 := by linarith

end Multi
#print axioms Multi.stein
#print axioms Multi.variance
#print axioms Multi.saving
#print axioms Multi.smooth_scale
#print axioms Multi.wedge
