import Inverse
/-! The squared envelope agrees exactly with the ordered extrema of
the original normalized costs. No minmax exchange is used. -/
noncomputable section
namespace Multi.Game
variable {S K : Type*} (G : Game S K)

def original (s : S) (k : K) (t : ℝ) :=
  sInf ((fun x : ℝ => x^2) '' (G.test s k).costs t)

theorem cost_test (s : S) (k : K) (t : ℝ) :
    G.original s k t = (G.test s k).price t ^ 2 :=
  ((G.test s k).squared t).symm

theorem cost_worst [Nonempty K] (s : S) (t : ℝ) :
    (⨆ k, G.original s k t) = G.worst s t ^ 2 := by
  have bound (k : K) : G.original s k t ≤ G.worst s t^2 := by
    rw [G.cost_test]
    exact pow_le_pow_left₀ ((G.test s k).lower ((G.test s k).nonneg _)) (G.below s k t) _
  refine le_antisymm (ciSup_le bound) ?_
  have h (k : K) : (G.test s k).price t ^ 2 ≤ ⨆ i, G.original s i t := by
    rw [← G.cost_test]
    exact le_ciSup ⟨G.worst s t^2,by rintro _ ⟨i,rfl⟩; exact bound i⟩ k
  have nn : 0 ≤ ⨆ i, G.original s i t := by
    obtain ⟨k⟩ := ‹Nonempty K›
    exact (sq_nonneg _).trans (h k)
  have hn := (G.positive t).le.trans (G.floor_le s t)
  rw [← Real.le_sqrt hn nn]
  exact ciSup_le fun k => (Real.le_sqrt ((G.test s k).lower ((G.test s k).nonneg _)) nn).2 (h k)

theorem value [Nonempty S] [Nonempty K] (t : ℝ) :
    G.threshold t = ⨅ s, ⨆ k, G.original s k t := by
  simp_rw [G.cost_worst]
  have lower (s) := pow_le_pow_left₀ (G.pos t).le (G.le_worst s t) 2
  refine le_antisymm (le_ciInf lower) ?_
  have h (s) : (⨅ j, G.worst j t ^ 2) ≤ G.worst s t^2 :=
    ciInf_le ⟨G.root t^2,by rintro _ ⟨i,rfl⟩; exact lower i⟩ s
  have hs : Real.sqrt (⨅ j, G.worst j t ^ 2) ≤ G.root t := by
    apply le_ciInf
    intro s
    exact Real.sqrt_le_iff.mpr ⟨(G.pos t).le.trans (G.le_worst s t),h s⟩
  exact (Real.sqrt_le_iff.mp hs).2

end Multi.Game
#print axioms Multi.Game.cost_test
#print axioms Multi.Game.cost_worst
#print axioms Multi.Game.value
