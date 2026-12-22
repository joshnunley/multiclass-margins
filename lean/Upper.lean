import Smooth
import Isotropic
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Multi
variable {E Ω H K S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nonempty K]

/-- Upper cubic estimate. The raw wall moment and facet hypotheses
refer to the affine partition and the two unsmoothed Jacobians. -/
theorem smooth_upper (G : Game S K) (s : S) (p : Projection.Smoothing Ω E)
    (J J' avg : H) {M a x r c h b L slope : ℝ}
    (hr : 0 < r) (hc : 0 ≤ c) (hm : 0 ≤ M) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (ht : ∀ᵐ i ∂p.μ, ⟪(p.cone i).R (p.z i),p.u i⟫ = 0)
    (hu : ∀ᵐ i ∂p.μ, ‖p.u i‖ ≤ ‖p.w i-p.z i‖)
    (h0 : Integrable p.old p.μ) (hn : Integrable p.newCost p.μ)
    (hw : Integrable p.walls p.μ) (hz : Integrable p.centered p.μ)
    (zero : (∫ i, p.centered i ∂p.μ)=0)
    (strip : (∫ i, p.walls i ∂p.μ) ≤ M*(a*x)^3)
    (energy : (∫ i, p.old i ∂p.μ)=r*c)
    (same : ‖J'‖^2=‖J‖^2) (copies : ⟪J,J'⟫=‖avg‖^2)
    (density : ‖J‖^2 ≤ r*h+L*(a*x)^2)
    (facet : 2*b*(a*x) ≤ ‖J-J'‖^2)
    (derivative : h=c-(-x)*slope/2)
    (large : r*slope ≤ b*a) (small : 2*L*(a*x) ≤ b)
    (output : G.Output (-x) r (∫ i, p.newCost i ∂p.μ) (‖avg‖^2) s) :
    G.threshold (-x) ≤ c + 6*M*a^3/r*x^3 := by
  have hcost := p.smoothing ht hu h0 hn hw hz zero strip
  rw [energy] at hcost
  obtain ⟨hs,hl⟩ := smooth_scale hx ha derivative large small
  have jac := saving same copies density facet hs hl
  have heq : r*(c + 6*M*a^3/r*x^3)=r*c+6*M*(a*x)^3 := by field_simp
  refine G.upper output hr (by positivity) (by rwa [heq]) ?_
  rw [heq]
  exact jac.trans (le_add_of_nonneg_right (by positivity))

end Multi
#print axioms Multi.smooth_upper
