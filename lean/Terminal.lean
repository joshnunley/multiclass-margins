import Completion

/-! The tilted price k is represented by the measure dk on dates. The
form of the residual expansion and its strip error are written inputs.
Here h is the square root of the terminal variance τ. -/
noncomputable section
namespace Multi
open MeasureTheory
structure Terminal where
  dk : Measure ℝ
  residual : ℝ → ℝ
  intR : Integrable residual dk
  intV : Integrable (fun s => 1-s) dk

namespace Terminal
variable (p : Terminal)

def V (r : ℝ) := r+r*(∫ s, 1-s ∂p.dk)
def bill (r c : ℝ) := r*c+(∫ s, p.residual s ∂p.dk)

theorem gain {r c d h η M : ℝ}
    (hr : 0 ≤ r) (hd : 0 ≤ d)
    (mass : η*h^2/2 ≤ (∫ s, 1-s ∂p.dk))
    (window : ∀ᵐ s ∂p.dk, s ≤ 1 ∧ 1-s ≤ h^2)
    (strip : ∀ᵐ s ∂p.dk, (1-s)*(r*(c+d)-M*Real.sqrt (1-s)) ≤ p.residual s)
    (hm : 0 ≤ M) (hh : 0 ≤ h) (small : 2*M*h ≤ r*d) :
    r*η*h^2*d/4 ≤ p.bill r c - c*p.V r := by
  have hlo : ∀ᵐ s ∂p.dk, (r*c + r*d/2)*(1-s) ≤ p.residual s := by
    filter_upwards [window,strip] with s hw hs
    have hs' := Real.sqrt_le_iff.mpr ⟨hh,hw.2⟩
    have hh' : r*c+r*d/2 ≤ r*(c+d)-M*Real.sqrt (1-s) := by
      linarith [mul_le_mul_of_nonneg_left hs' hm]
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hh' (sub_nonneg.mpr hw.1)).trans hs
  have hi := integral_mono_ae (p.intV.const_mul _) p.intR hlo
  rw [integral_const_mul] at hi
  unfold bill V
  linarith [mul_le_mul_of_nonneg_left mass (mul_nonneg hr hd)]

theorem smallWindow {r d a M : ℝ} (hd : 0 ≤ d) (h : 2*M*a ≤ r) :
    2*M*(a*d) ≤ r*d := by linarith [mul_le_mul_of_nonneg_right h hd]

/-- Uniform absorption of a wall loss, keeping half of the gain. -/
theorem absorb {r η d C a : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ η) (small : 32*η*C*a ≤ r) :
    4*η^2*C*(a*d)^3 ≤ r*η*(a*d)^2*d/8 := by
  have aux := mul_le_mul_of_nonneg_right small
    (show 0 ≤ η*a^2*d^3 by positivity)
  linarith

end Terminal
end Multi
#print axioms Multi.Terminal.gain
#print axioms Multi.Terminal.smallWindow
#print axioms Multi.Terminal.absorb
