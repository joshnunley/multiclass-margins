import Completion
/-! Upper bound for the displacement energy after smoothing. The
averaging identity pairs the mean displacement against the centered
residual. The event in the strip bound is exactly failure of affinity. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Multi.Projection
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace Ω]

def crossingCost (A : Projection E) (z w u : E) : ℝ := by
  classical
  exact if A.P w-A.P z=u then 0 else ‖w-z‖^2

theorem smoothPoint (A : Projection E) (z w u D : E)
    (tangent : ⟪A.R z,u⟫ = 0) (hu : ‖u‖ ≤ ‖w-z‖) :
    ‖D‖^2 ≤ ‖A.R z‖^2 + 6*A.crossingCost z w u +
       2*⟪D,D-(A.R z+(A.P w-A.P z-u))⟫ := by
  let e := A.P w-A.P z-u
  have main : ‖A.R z+e‖^2 ≤ ‖A.R z‖^2 + 6*A.crossingCost z w u := by
    unfold e crossingCost
    split
    · rename_i h
      simp [h]
    · rw [norm_add_sq_real]
      linarith [(A.cross z w u tangent).2,pow_le_pow_left₀ (norm_nonneg _) (A.remainder z w u hu) 2]
  have hn := sq_nonneg ‖D-(A.R z+e)‖
  rw [norm_sub_sq_real] at hn
  rw [inner_sub_right,real_inner_self_eq_norm_sq]
  unfold e at *
  linarith

structure Smoothing (Ω E : Type*) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  μ : Measure Ω
  cone : Ω → Projection E
  z : Ω → E
  w : Ω → E
  u : Ω → E
  D : Ω → E

namespace Smoothing
variable (p : Smoothing Ω E)
def old (i : Ω) := ‖(p.cone i).R (p.z i)‖^2
def newCost (i : Ω) := ‖p.D i‖^2
def walls (i : Ω) := (p.cone i).crossingCost (p.z i) (p.w i) (p.u i)
def centered (i : Ω) :=
  let A := p.cone i
  ⟪p.D i,p.D i-(A.R (p.z i)+(A.P (p.w i)-A.P (p.z i)-p.u i))⟫

theorem smoothing {M σ : ℝ}
    (ht : ∀ᵐ i ∂p.μ, ⟪(p.cone i).R (p.z i),p.u i⟫ = 0)
    (hu : ∀ᵐ i ∂p.μ, ‖p.u i‖ ≤ ‖p.w i-p.z i‖)
    (ho : Integrable p.old p.μ) (hn : Integrable p.newCost p.μ)
    (hw : Integrable p.walls p.μ) (hm : Integrable p.centered p.μ)
    (zero : (∫ i, p.centered i ∂p.μ)=0)
    (strip : (∫ i, p.walls i ∂p.μ) ≤ M*σ^3) :
    (∫ i, p.newCost i ∂p.μ) ≤ (∫ i, p.old i ∂p.μ)+6*M*σ^3 := by
  have h : (∫ i, p.newCost i ∂p.μ) ≤
      ∫ i, p.old i+6*p.walls i+2*p.centered i ∂p.μ := by
    apply integral_mono_ae hn ((ho.add (hw.const_mul _)).add (hm.const_mul _))
    filter_upwards [ht,hu] with i h g
    exact (p.cone i).smoothPoint _ _ _ _ h g
  rw [integral_add (show Integrable (fun i => p.old i+6*p.walls i) p.μ from ho.add (hw.const_mul 6)) (hm.const_mul 2),
    integral_add ho (hw.const_mul 6),integral_const_mul,integral_const_mul,zero] at h
  linarith

end Smoothing
end Multi.Projection
#print axioms Multi.Projection.smoothPoint
#print axioms Multi.Projection.Smoothing.smoothing
