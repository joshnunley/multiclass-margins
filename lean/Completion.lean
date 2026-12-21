import Wall
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Average over the label, path, random date with law dk/β and
independent completion. All functions on Ω may depend on this record. -/
noncomputable section
namespace Multi
open MeasureTheory
open scoped RealInnerProductSpace
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Completion (Ω E : Type*) [MeasurableSpace Ω] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  μ : Measure Ω
  cone : Ω → Projection E
  z : Ω → E
  w : Ω → E
  β : ℝ

namespace Completion
variable (p : Completion Ω E)

def wall (i : Ω) := (p.cone i).penalty (p.z i) (p.w i) p.β
def error (Y : Ω → E) (i : Ω) := Y i-(p.cone i).P (p.z i)
def first (Y : Ω → E) (i : Ω) :=
  ‖p.error Y i‖^2 + 2*⟪p.error Y i,(p.cone i).tilted (p.z i) (p.w i) p.β⟫

theorem reopt {Y : Ω → E} (fit : ∀ᵐ i ∂p.μ, Y i ∈ (p.cone i).feasible)
    (hi : Integrable p.wall p.μ) (he : Integrable (p.first Y) p.μ) :
    -(p.β^2 * ∫ i, p.wall i ∂p.μ) ≤ ∫ i, p.first Y i ∂p.μ := by
  rw [← neg_mul,← integral_const_mul]
  apply integral_mono_ae (hi.const_mul _) he
  filter_upwards [fit] with i h
  rw [neg_mul]
  exact (p.cone i).saved p.β h

theorem allowance {Y : Ω → E} {x y C h η : ℝ}
    (fit : ∀ᵐ i ∂p.μ, Y i ∈ (p.cone i).feasible)
    (hi : Integrable p.wall p.μ) (he : Integrable (p.first Y) p.μ)
    (size : |p.β| ≤ 2*η)
    (strip : (∫ i, p.wall i ∂p.μ) ≤ C*h^3)
    (expand : (∫ i, p.first Y i ∂p.μ) ≤ y-x) :
    x - 4*η^2*C*h^3 ≤ y := by
  have hn : 0 ≤ (∫ i, p.wall i ∂p.μ) := by
    apply integral_nonneg
    intro i
    change 0 ≤ (p.cone i).penalty (p.z i) (p.w i) p.β
    unfold Projection.penalty
    split
    · exact le_rfl
    · exact sq_nonneg _
  have hs : p.β^2 ≤ (2*η)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) size 2
  linarith [p.reopt fit hi he,mul_le_mul hs strip hn (sq_nonneg _)]

end Completion
end Multi
#print axioms Multi.Completion.reopt
#print axioms Multi.Completion.allowance
