import Pursuit.ColorCut
/-! The branching parameters themselves are the positive grid points.
The code at depth zero is dealt with separately. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Color
variable {B J : Type} [MeasurableSpace B] {a : Shape B J} {q : ℕ → ℝ} {n : ℕ}

inductive Schedule : {B J : Type} → [MeasurableSpace B] → Shape B J → ℕ → (ℕ → ℝ) → Prop
  | tip (q : ℕ → ℝ) : Schedule endTree 0 q
  | branch {B J : Type} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
      [Countable J] {a : Shape B J} {q : ℕ → ℝ} {n : ℕ}
      (e : Layer a) (p : q 0 = e.s) (h : Schedule a n (fun j => q (j+1))) :
      Schedule e.tree (n+1) q

theorem Schedule.built (h : Schedule a n q) : Built a := by
  induction h with
  | tip => exact .tip
  | branch e _ _ ih => exact .node ih e

theorem Schedule.height (h : Schedule a n q) (i j : J) : a.dist i j ≤ n := by
  induction h with
  | tip => exact le_rfl
  | branch _ _ _ ih =>
    simp only [Layer.tree,depth]
    split
    · exact Nat.succ_le_succ (ih _ _)
    exact Nat.zero_le _

theorem Schedule.range (h : Schedule a n q) :
    a.cap ≤ 1 ∧ ∀ i < n, q i ∈ Ioo (0:ℝ) 1 := by
  induction h with
  | tip => exact ⟨le_rfl,by simp⟩
  | branch e p _ ih =>
    refine ⟨(e.lt.trans_le ih.1).le,?_⟩
    rintro (_|i) hi
    · rw [p]
      exact ⟨e.pos,e.lt.trans_le ih.1⟩
    exact ih.2 i (Nat.lt_of_succ_lt_succ hi)

theorem Schedule.choose (h : Schedule a n q) (i : ℕ) (hi : i < n) :
    ∃ u, Chosen a (q i) (i+1) u := by
  induction h generalizing i with
  | tip => omega
  | branch e p child ih =>
    cases i with
    | zero =>
      rw [p]
      exact ⟨_,Chosen.here child.built e⟩
    | succ j =>
      obtain ⟨_,k⟩ := ih j (Nat.lt_of_succ_lt_succ hi)
      exact ⟨_,Chosen.down k e⟩

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.Schedule.height
#print axioms Projection.Cascade.Color.Schedule.range
#print axioms Projection.Cascade.Color.Schedule.choose
