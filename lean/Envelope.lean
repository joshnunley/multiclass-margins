import Trial

/-! Take a singleton schedule index for full access, with all compatible
pairs as prices. For restricted access the schedule is chosen first. -/
noncomputable section
namespace Multi

structure Game (S K : Type*) where
  test : S → K → Trial
  floor : ℝ → ℝ
  positive : ∀ t, 0 < floor t
  identity : ∀ s t, ∃ k, floor t ≤ (test s k).price t
  large : ∀ b, ∃ t, b < floor t
  stop : ∀ t ε : ℝ, 0 < ε → ∃ z < t, ∀ s k, (test s k).price z ≤ ε

namespace Game
variable {S K : Type*} (G : Game S K)

def worst (s : S) (t : ℝ) := ⨆ k, (G.test s k).price t
def root (t : ℝ) := ⨅ s, G.worst s t
def threshold (t : ℝ) := (G.root t)^2

theorem below (s : S) (k : K) (t : ℝ) : (G.test s k).price t ≤ G.worst s t := by
  obtain ⟨z,hz,h⟩ := G.stop t 1 one_pos
  apply le_ciSup _ k
  refine ⟨1+(t-z), ?_⟩
  rintro _ ⟨k',rfl⟩
  exact ((G.test s k').shift _ _ hz.le).trans (add_le_add_left (h s k') _)

theorem floor_le (s : S) (t : ℝ) : G.floor t ≤ G.worst s t := by
  obtain ⟨k,hk⟩ := G.identity s t
  exact hk.trans (G.below s k t)

theorem le_worst (s : S) (t : ℝ) : G.root t ≤ G.worst s t := by
  apply ciInf_le _ s
  refine ⟨G.floor t, ?_⟩
  rintro _ ⟨s',rfl⟩
  exact G.floor_le s' t

theorem lower [Nonempty S] (t : ℝ) : G.floor t ≤ G.root t := le_ciInf fun s => G.floor_le s t

theorem pos [Nonempty S] (t : ℝ) : 0 < G.root t := (G.positive t).trans_le (G.lower t)

theorem uniform [Nonempty S] [Nonempty K] {x y a b : ℝ} (ha : 0 < a)
    (h : ∀ s k, (G.test s k).price x ≤ a * (G.test s k).price y + b) :
    G.root x ≤ a * G.root y + b := by
  rw [← sub_le_iff_le_add, ← div_le_iff₀' ha]
  apply le_ciInf
  intro s
  rw [div_le_iff₀' ha, sub_le_iff_le_add]
  refine (G.le_worst s x).trans (ciSup_le fun k => ?_)
  exact (h s k).trans (add_le_add_left (mul_le_mul_of_nonneg_left (G.below s k y) ha.le) _)

theorem increasing [Nonempty S] [Nonempty K] : StrictMono G.root := by
  intro x y hxy
  obtain ⟨z,hz,h⟩ := G.stop x (G.floor x/2) (half_pos (G.positive x))
  let q := (x-z)/(y-z)
  have hd : 0 < y-z := sub_pos.mpr (hz.trans hxy)
  have hq : 0 < q := div_pos (sub_pos.mpr hz) hd
  have hq1 : q < 1 := (div_lt_one hd).mpr (by linarith)
  have eq : (1-q)*z+q*y=x := by
    dsimp [q]; field_simp; ring
  have bound : G.root x ≤ q*G.root y + (1-q)*(G.floor x/2) := by
    apply G.uniform hq
    intro s k
    have hc := (G.test s k).convex z y q hq.le hq1.le
    rw [eq] at hc
    linarith [mul_le_mul_of_nonneg_left (h s k) (sub_nonneg.mpr hq1.le)]
  by_contra! bad
  linarith [mul_le_mul_of_nonneg_left bad hq.le,
    mul_pos (sub_pos.mpr hq1) (show 0 < G.root x-G.floor x/2 by
      linarith [G.lower x,G.positive x])]

theorem shift [Nonempty S] [Nonempty K] (x y : ℝ) (h : x ≤ y) : G.root y ≤ G.root x+(y-x) := by
  simpa using G.uniform (x:=y) (y:=x) (b:=y-x) one_pos
    (fun s k => by simpa using (G.test s k).shift _ _ h)

theorem choose [Nonempty S] {t b : ℝ} (h : G.root t < b) : ∃ s, ∀ k, (G.test s k).price t < b := by
  have hex : ∃ s, G.worst s t < b := by
    by_contra! bad
    exact h.not_ge (le_ciInf bad)
  obtain ⟨s,hs⟩ := hex
  exact ⟨s,fun k => (G.below s k t).trans_lt hs⟩

end Game
end Multi

#print axioms Multi.Game.below
#print axioms Multi.Game.le_worst
#print axioms Multi.Game.lower
#print axioms Multi.Game.uniform
#print axioms Multi.Game.increasing
#print axioms Multi.Game.shift
#print axioms Multi.Game.choose
