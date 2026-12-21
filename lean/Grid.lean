import Separation

/-! A continuous price can test a finite grid by a ramp immediately
before each grid point. In the application, f is the separating PSD
functional and its argument records all grid residuals at once. -/
noncomputable section
namespace Multi.Region
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Region E)

/-- For a given functional use the *averaged* tuples on the ramps.
Budget convergence and residual monotonicity are separate inputs.
The term β pays for the small positive definite initial floor. -/
structure Ramp (B : E) (f : E →L[ℝ] ℝ) (ε : ℝ) where
  budget : E
  β : ℝ
  accurate : f budget + β < f B+ε
  /-- At the chosen price, a single feasible control beats its budget. -/
  choice : E
  genuine : choice ∈ A.errors
  averaged : E
  decreases : averaged - choice ∈ A.slack
  pays : f averaged ≤ f budget + β

theorem price_close {B : E}
    (ramp : ∀ f : E →L[ℝ] ℝ, A.positive f → ∀ ε > 0, Nonempty (A.Ramp B f ε))
    (η : ℝ) (hη : 0 < η) :
    ∃ x ∈ A.errors, ∃ y ∈ A.slack, ‖B-(x+y)‖ < η := by
  refine A.simultaneous ?_ _ hη
  intro f hf ε hε
  obtain ⟨p⟩ := ramp f hf ε hε
  have hm := hf _ p.decreases
  rw [map_sub] at hm
  exact ⟨p.choice,p.genuine,(sub_nonneg.mp hm).trans_lt (p.pays.trans_lt p.accurate)⟩

/-- A unit direction test of the approximate tuple is at most the
target quadratic form plus the norm tolerance. -/
theorem direction {B x y : E} {η : ℝ}
    (hy : y ∈ A.slack) (h : ‖B-(x+y)‖ < η)
    (f : E →L[ℝ] ℝ) (hf : A.positive f) (hn : ‖f‖ ≤ 1) :
    f x ≤ f B + η := by
  have hu := f.le_of_opNorm_le hn (B-(x+y))
  rw [map_sub,map_add,Real.norm_eq_abs,one_mul] at hu
  linarith [neg_le_abs (f B-(f x+f y)),hf _ hy]

end Multi.Region
#print axioms Multi.Region.price_close
#print axioms Multi.Region.direction
