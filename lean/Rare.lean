import Reciprocal
import Envelope

/-! A one-competitor obstruction. p is the probability of the single
label and violation jointly. Taking a fixed positive-definite floor
costing at most 1/a² gives a budget at most 9/a². -/
noncomputable section
namespace Multi.Rare
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {p b a : ℝ}

theorem Grid.obstruction (g : Grid E p) (n : ℕ)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 < a)
    (pair : b*p/a ≤ ⟪g.X n,g.Y n⟫) :
    b^2*p/(2*a^2) ≤ g.primal n := by
  let t := b/(2*a)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have aux := mul_le_mul_of_nonneg_left pair (show 0 ≤ 2*t by positivity)
  have h := mul_le_mul_of_nonneg_left (g.reciprocal hp n) (sq_nonneg t)
  have he : b^2*p/(2*a^2) = 2*t*(b*p/a)-t^2*(2*p) := by dsimp [t]; field_simp; ring
  rw [he]
  linarith [g.weighted t n]

def Detects (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p b a : ℝ) (A : Trial) (t : ℝ) :=
  ∀ x ∈ A.costs t, ∀ ε > 0, ∃ (g : Grid E p) (n : ℕ),
    b*p/a ≤ ⟪g.X n,g.Y n⟫ ∧ g.primal n ≤ x^2*(9/a^2)+ε

theorem Detects.lower {A : Trial} {t : ℝ} (h : Detects E p b a A t)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 < a) :
    b^2*p/18 ≤ (A.price t)^2 := by
  rw [Trial.squared]
  apply le_csInf ((A.feasible t).image _)
  rintro _ ⟨x,hx,rfl⟩
  have hu : b^2*p/(2*a^2) ≤ x^2*(9/a^2) := by
    apply le_of_forall_pos_lt_add
    intro ε he
    obtain ⟨g,n,hpair,hx'⟩ := h x hx _ (half_pos he)
    linarith [g.obstruction n hp hb ha hpair]
  field_simp at hu
  linarith

theorem all_schedules {S K : Type*} [Nonempty S] (G : Game S K)
    {t : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 < a)
    (tests : ∀ s, ∃ k, Detects E p b a (G.test s k) t) :
    b^2*p/18 ≤ G.threshold t := by
  apply (Real.sqrt_le_iff.mp ?_).2
  apply le_ciInf
  intro s
  obtain ⟨k,h⟩ := tests s
  exact (Real.sqrt_le_iff.mpr ⟨(G.test s k).lower ((G.test s k).nonneg _),
    h.lower hp hb ha⟩).trans (G.below s k t)

end Multi.Rare
#print axioms Multi.Rare.Grid.obstruction
#print axioms Multi.Rare.Detects.lower
#print axioms Multi.Rare.all_schedules
