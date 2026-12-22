import Pursuit.ColorModel
/-! Reduce one-step attachments to the data of a cut in an actual
finite tree. The branch parameter must be the mass strictly below
the selected threshold. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Clock.Sign.Grid
open Projection.Cascade Projection.Cascade.Color Projection.Observation
variable {c x s t : ℝ} {b : ℝ → ℝ} {m : Model c} {h : Grid m b}
    {u : m.J → ℕ} {k : ℕ}

def level (e : Chosen h.shape s k u)
    (code : ∀ i j, k ≤ h.depth i j ↔ x ≤ h.code (h.depth i j)) : Sign.Level h.tree x where
  address := u
  exactLevel := fun i j => (e.address i j).trans (code i j)

def attachAt (e : Chosen h.shape s k u)
    (code : ∀ i j, k ≤ h.depth i j ↔ x ≤ h.code (h.depth i j))
    (p : Paint h.shape s u Unit t) : Attachment (level e code) s t where
  m := aux p
  path := id
  depth := h.depth
  decoder := h.code
  same := fun _ _ => rfl
  agree := p.y.agree
  attach := attach p
  before := attachment_law p p.prior
  after := attachment_law p p.post
  init := by
    filter_upwards [((aux p).d.coupled (aux p).initial).1.quasiMeasurePreserving.ae
      (aligned p)] with z hz
    exact ⟨hz,fun j v => p.value j z.1 z.2 v⟩
  post := by
    have q : MeasurePreserving (fun z : (aux p).P × (aux p).A => (aux p).d.forget z.2)
        ((aux p).initial ⊗ₘ (aux p).d.tilted) (aux p).d.bare :=
      forget_parent _ (aux p).d.measurable (Eventually.of_forall (aux p).d.new_law)
    filter_upwards [q.quasiMeasurePreserving.ae (aligned p)] with z hz
    exact ⟨hz,fun j v => p.value j z.1 z.2 v⟩

theorem signs_at (e : Chosen h.shape s k u)
    (code : ∀ i j, k ≤ h.depth i j ↔ x ≤ h.code (h.depth i j)) :
    Attached (level e code) s :=
  Eventually.of_forall fun t _ => ⟨attachAt e code (e.paint Unit t).some⟩

def calibrated (g : Grid m b) : Prop := ∀ y,
  ((∀ i j, y ≤ g.code (g.depth i j)) ∧ (uniform.map b).real (Ici y) = 1) ∨
  ((∀ i j, g.code (g.depth i j) < y) ∧ (uniform.map b).real (Ici y) = 0) ∨
  ∃ l v, Chosen g.shape (1 - (uniform.map b).real (Ici y)) l v ∧
    ∀ i j, l ≤ g.depth i j ↔ y ≤ g.code (g.depth i j)

theorem marking (g : h.calibrated) : h.marked := by
  intro y
  rcases g y with r|r|⟨l,v,e,q⟩
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  exact Or.inr (Or.inr ⟨level e q,signs_at e q⟩)

end Projection.Clock.Sign.Grid
#print axioms Projection.Clock.Sign.Grid.attachAt
#print axioms Projection.Clock.Sign.Grid.signs_at
#print axioms Projection.Clock.Sign.Grid.marking
