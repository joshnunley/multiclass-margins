import Pair
import Terminal
import Envelope

/-! One final-interval price forces a cubic gap for the full-access
envelope. The fields record the quantitative strip estimates, budget
and identities for the chosen experiment. -/
noncomputable section
namespace Multi
open MeasureTheory
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Tilt (p : Completion Ω E) (s : Ω ≃ᵐ Ω) (T : Terminal)
    (r c d a M C η : ℝ) : Prop where
  positive : 0 < r
  advantage : 0 < d
  scale : 0 < a
  tilt : 0 < η
  stripConstant : 0 ≤ M
  shortWindow : 2*M*a ≤ r
  smallTilt : 32*η*C*a ≤ r
  height : |p.β| ≤ 2*η
  volume : 0 < T.V r
  budget : T.V r ≤ 2*r
  mass : η*(a*d)^2/2 ≤ (∫ t, 1-t ∂T.dk)
  window : ∀ᵐ t ∂T.dk, t ≤ 1 ∧ 1-t ≤ (a*d)^2
  residual : ∀ᵐ t ∂T.dk, (1-t)*(r*(c+d)-M*Real.sqrt (1-t)) ≤ T.residual t
  swap : p.Symmetric s
  intW : Integrable p.wall p.μ
  intR : Integrable (p.cost s p.near) p.μ
  priceR : (∫ i, p.cost s p.near i ∂p.μ) = T.bill r c
  walls : (∫ i, p.wall i ∂p.μ) ≤ C*(a*d)^3

namespace Tilt
variable {p : Completion Ω E} {s : Ω ≃ᵐ Ω} {T : Terminal} {r c d a M C η : ℝ}
    (g : Tilt p s T r c d a M C η)
include g

theorem pointwise {Y : Ω → E} (fit : ∀ᵐ i ∂p.μ, Y i ∈ (p.cone i).feasible)
    (h : Integrable (p.first Y) p.μ) (hy : Integrable (p.cost s Y) p.μ) :
    (c + η*a^2/16*d^3)*T.V r ≤ ∫ i, p.cost s Y i ∂p.μ := by
  have gain := T.gain g.positive.le g.advantage.le g.mass g.window g.residual
    g.stripConstant (mul_pos g.scale g.advantage).le
    (Terminal.smallWindow g.advantage.le g.shortWindow)
  have loss := p.allowance fit g.intW h g.height g.walls (g.swap.expand h hy g.intR)
  rw [g.priceR] at loss
  have cheap := Terminal.absorb g.advantage.le g.tilt.le g.smallTilt
  have compare := mul_le_mul_of_nonneg_left g.budget
    (mul_nonneg (mul_nonneg g.tilt.le (sq_nonneg a)) (pow_nonneg g.advantage.le 3))
  linarith

theorem test {A : Trial} {t : ℝ}
    (realize : ∀ x ∈ A.costs t, ∃ Y : Ω → E, (∀ᵐ i ∂p.μ, Y i ∈ (p.cone i).feasible) ∧
      Integrable (p.first Y) p.μ ∧ Integrable (p.cost s Y) p.μ ∧
      (∫ i, p.cost s Y i ∂p.μ) = x^2*T.V r) :
    c+η*a^2/16*d^3 ≤ (A.price t)^2 := by
  rw [Trial.squared]
  apply le_csInf ((A.feasible t).image _)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨Y,fit,h,hy,eq⟩ := realize x hx
  have bound := g.pointwise fit h hy
  rw [eq] at bound
  exact le_of_mul_le_mul_right bound g.volume

theorem full {K : Type*} (G : Game Unit K) (k : K) {t : ℝ}
    (realize : ∀ x ∈ (G.test () k).costs t, ∃ Y : Ω → E,
      (∀ᵐ i ∂p.μ, Y i ∈ (p.cone i).feasible) ∧
      Integrable (p.first Y) p.μ ∧ Integrable (p.cost s Y) p.μ ∧
      (∫ i, p.cost s Y i ∂p.μ) = x^2*T.V r) :
    c < G.threshold t ∧ c+η*a^2/16*d^3 ≤ G.threshold t := by
  have le : (G.test () k).price t ≤ G.root t := by
    apply le_ciInf
    intro u
    cases u
    exact G.below () k t
  have nn : 0 ≤ (G.test () k).price t :=
    (G.test () k).lower ((G.test () k).nonneg _)
  have bound := (g.test realize).trans (pow_le_pow_left₀ nn le 2)
  have positive := mul_pos (div_pos (mul_pos g.tilt (pow_pos g.scale 2))
    (show (0:ℝ)<16 by norm_num)) (pow_pos g.advantage 3)
  exact ⟨(lt_add_of_pos_right _ positive).trans_le bound,bound⟩

end Tilt
end Multi
#print axioms Multi.Tilt.pointwise
#print axioms Multi.Tilt.test
#print axioms Multi.Tilt.full
