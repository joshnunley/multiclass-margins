import Pursuit.ClockLaw
/-! One new replica. The largest threshold on a new edge controls
all the other new edges by ultrametricity. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Clock
abbrev Square (n : ℕ) := Fin n × Fin n → ℝ
abbrev Table := ℕ → ℕ → ℝ

structure Similarity (y : Table) (c : ℝ) : Prop where
  diag : ∀ i, y i i = c
  symm : ∀ i j, y i j = y j i
  ultr : ∀ i j k, min (y i j) (y i k) ≤ y j k

def cut (n : ℕ) (y : Table) : Square n := fun z => y z.1 z.2
variable {n : ℕ}
def prev (b : Square (n+1)) : Square n := fun z => b (z.1.castSucc,z.2.castSucc)
def need (b : Square (n+1)) (i : Fin n) :=
  max (b (i.castSucc,Fin.last n)) (b (Fin.last n,i.castSucc))

def kept (b : Square (n+1)) (c : ℝ) (i : Fin n) :=
  {y : Square n | b (Fin.last n,Fin.last n) ≤ c ∧ prev b ≤ y ∧ ∀ j, need b j ≤ y (i,j)}

theorem kept_meas (b : Square (n+1)) (c : ℝ) (i : Fin n) :
    MeasurableSet (kept b c i) := by
  unfold kept
  simp only [Pi.le_def,ofPred_and,ofPred_forall]
  exact (measurableSet_le measurable_const measurable_const).inter
    ((MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _)).inter
      (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (measurable_pi_apply _)))

variable {y : Table} {c : ℝ}
theorem Similarity.step (h : Similarity y c) (b : Square (n+1)) :
    b ≤ cut (n+1) y ↔ b (Fin.last n,Fin.last n) ≤ c ∧
      prev b ≤ cut n y ∧ ∀ j, need b j ≤ y j n := by
  constructor
  · intro e
    refine ⟨?_,fun z => e (z.1.castSucc,z.2.castSucc),fun j => max_le (e _) ?_⟩
    · simpa [cut,h.diag] using e (Fin.last n,Fin.last n)
    · rw [h.symm]
      exact e (Fin.last n,j.castSucc)
  rintro ⟨a,k,hh⟩ ⟨i,j⟩
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simpa [cut,h.diag] using a
  · rename_i j
    change b (Fin.last n,j.castSucc) ≤ y n j
    rw [h.symm]
    exact (le_max_right _ _).trans (hh j)
  · rename_i i
    exact (le_max_left _ _).trans (hh i)
  · rename_i i j
    exact k (i,j)

theorem Similarity.largest (h : Similarity y c) (b : Square (n+1)) (i : Fin n)
    (hm : ∀ j, need b j ≤ need b i) :
    b ≤ cut (n+1) y ↔ cut n y ∈ kept b c i ∧ need b i ≤ y i n := by
  rw [h.step]
  constructor
  · rintro ⟨a,r,g⟩
    refine ⟨⟨a,r,fun j => ?_⟩,g i⟩
    have e := h.ultr n i j
    rw [h.symm n i,h.symm n j] at e
    exact (le_min ((hm j).trans (g i)) (g j)).trans e
  rintro ⟨⟨a,r,g⟩,k⟩
  exact ⟨a,r,fun j => (le_min (g j) ((hm j).trans k)).trans (h.ultr i j n)⟩

end Projection.Clock
#print axioms Projection.Clock.Similarity.step
#print axioms Projection.Clock.Similarity.largest
