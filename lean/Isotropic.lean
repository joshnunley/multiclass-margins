import Envelope
import Derivative

/-! On S_s=sI write the price as initial trace m and remaining
integrated trace h. The conditional Gaussian Poincaré inequality supplies
the scalar bound on the integrated residual. -/
noncomputable section
namespace Multi

structure Charge (A : Trial) (t r energy jac : ℝ) where
  x : ℝ
  fit : x ∈ A.costs t
  m : ℝ
  h : ℝ
  positive : 0 < m
  nonneg : 0 ≤ h
  residual : ℝ
  cost : r * x^2 * (m+h) = m*energy+residual
  poincare : residual ≤ h*jac

namespace Game
variable {S K : Type*} (G : Game S K)

def Output (t r energy jac : ℝ) (s : S) :=
  ∀ k : K, Nonempty (Charge (G.test s k) t r energy jac)

theorem upper [Nonempty K] {t r energy jac b : ℝ} {s : S}
    (fit : G.Output t r energy jac s) (hr : 0 < r) (hb : 0 ≤ b)
    (he : energy ≤ r*b) (hj : jac ≤ r*b) :
    G.threshold t ≤ b := by
  have h : G.worst s t ≤ Real.sqrt b := by
    apply ciSup_le
    intro k
    obtain ⟨p⟩ := fit k
    refine ((G.test s k).entry p.fit).trans ?_
    apply Real.le_sqrt ((G.test s k).nonneg t p.x p.fit) hb |>.mpr
    apply le_of_mul_le_mul_left _ hr
    apply le_of_mul_le_mul_right _ (add_pos_of_pos_of_nonneg p.positive p.nonneg)
    linarith [p.cost,p.poincare,mul_le_mul_of_nonneg_left he p.positive.le,
      mul_le_mul_of_nonneg_left hj p.nonneg]
  let : Nonempty S := ⟨s⟩
  exact (Real.le_sqrt (G.pos _).le hb).mp ((G.le_worst s t).trans h)

theorem nonnegative [Nonempty K] {t r c h slope : ℝ} {s : S}
    (fit : G.Output t r (r*c) (r*h) s)
    (hr : 0 < r) (ht : 0 ≤ t) (hc : 0 ≤ c) (hs : 0 ≤ slope)
    (steinIdentity : h=c-t*slope/2)
    (identity : G.floor t^2 = c) :
    G.threshold t = c := by
  let : Nonempty S := ⟨s⟩
  refine le_antisymm (G.upper fit hr hc le_rfl ?_) ?_
  · apply mul_le_mul_of_nonneg_left _ hr.le
    linarith [mul_nonneg ht hs]
  · rw [← identity]
    exact pow_le_pow_left₀ (G.positive _).le (G.lower _) 2

end Game
end Multi
#print axioms Multi.Game.upper
#print axioms Multi.Game.nonnegative
