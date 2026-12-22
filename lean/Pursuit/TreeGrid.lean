import Pursuit.StepPrice
import Pursuit.Plan
/-! **Trees with given levels.** Every finite set of times is the set of levels of a tree. A path that
is constant between the levels of a tree is constant between those of any finer tree. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered Projection.Observation Projection.Pressure Projection.Clock.Bulk Projection.Clock
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The levels of a tree from a set of times. -/
def grid (F : Finset ℝ) : Fin F.card → ℝ := F.orderEmbOfFin rfl

theorem grid_mono (F : Finset ℝ) : StrictMono (grid F) := (F.orderEmbOfFin rfl).strictMono

theorem grid_mem (F : Finset ℝ) (i) : grid F i ∈ F := F.orderEmbOfFin_mem rfl i

theorem grid_onto (F : Finset ℝ) {x : ℝ} (hx : x ∈ F) : ∃ i, grid F i = x := by
  have := F.range_orderEmbOfFin rfl
  have h : x ∈ Set.range (F.orderEmbOfFin rfl) := by rw [this]; exact hx
  exact h

theorem code_mem {k : ℕ} (s : Fin k → ℝ) (d : ℕ) (hd : d ≤ k) : code s d = 0 ∨ ∃ i, code s d = s i := by
  rcases d with _ | d
  · exact .inl rfl
  · exact .inr ⟨⟨d, hd⟩, code_succ (s := s) ⟨d, hd⟩⟩

/-- **Finer trees.** -/
theorem Fits.finer {β : ℝ → Mat r} {k l : ℕ} {s : Fin k → ℝ} {t : Fin l → ℝ} (h : Fits s β) (t0 : ∀ i, 0 < t i) (t1 : ∀ i, t i < 1) (tm : StrictMono t) (sub : ∀ i, ∃ j, t j = s i) : Fits t β where
  h0 := t0
  h1 := t1
  hm := tm
  eq x hx := by
    obtain ⟨⟨j, hj, ej⟩, h2, h3⟩ := round_cell t0 tm hx.1
    have y0 : 0 ≤ round t x := by rw [ej]; exact code_nonneg t0 j
    have y : round t x ∈ Ico (0:ℝ) 1 := ⟨y0, h2.trans_lt hx.2⟩
    have e : passed s (round t x) = passed s x := by
      unfold passed
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun q => q.trans h2, fun q => ?_⟩
      obtain ⟨j, hj⟩ := sub i
      have c := h3 (j + 1) j.2
      rw [code_succ j, hj] at c
      exact c q
    rw [h.eq x hx, h.eq _ y, round, round, e]

/-- The times of a regular grid. -/
def ticks (n : ℕ) : Finset ℝ := (Finset.range n).image fun j : ℕ => ((j:ℝ) + 1) / (n + 1)

theorem ticks_in {n : ℕ} {x : ℝ} (hx : x ∈ ticks n) : 0 < x ∧ x < 1 := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hj
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; linarith

/-- **The rounding of a fine tree.** -/
theorem round_near {k : ℕ} {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {n : ℕ} (sub : ∀ x ∈ ticks n, ∃ i, s i = x) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : |round s x - x| ≤ 1 / (n + 1) := by
  obtain ⟨-, h2, h3⟩ := round_cell h0 hm hx.1
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2)]
  have p : (0:ℝ) < n + 1 := by positivity
  set j := ⌊x * (n + 1)⌋₊ with hj
  have a : (j:ℝ) ≤ x * (n + 1) := Nat.floor_le (mul_nonneg hx.1 p.le)
  have b : x * (n + 1) < j + 1 := Nat.lt_floor_add_one _
  have c : (j:ℝ) / (n + 1) ≤ round s x := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h, Nat.cast_zero, zero_div]
      exact h3 0 (Nat.zero_le _) hx.1
    · have jn : j ≤ n := by
        have : (j:ℝ) < n + 1 := a.trans_lt (by nlinarith [hx.2])
        exact Nat.lt_succ_iff.mp (by exact_mod_cast this)
      have m : (j:ℝ) / (n + 1) ∈ ticks n := Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), by rw [Nat.cast_pred h, sub_add_cancel]⟩
      obtain ⟨i, hi⟩ := sub _ m
      have q := h3 (i + 1) i.2
      rw [code_succ i, hi] at q
      exact q ((div_le_iff₀ p).mpr a)
  have e : x < (j:ℝ) / (n + 1) + 1 / (n + 1) := by rw [← add_div, lt_div_iff₀ p]; exact b
  linarith

/-- **A sequence of finer and finer trees** that contain given levels, and end above them. -/
theorem exists_grids {l : ℕ} (t : Fin l → ℝ) (t0 : ∀ i, 0 < t i) (t1 : ∀ i, t i < 1) : ∃ (k : ℕ → ℕ) (s : ∀ n, Fin (k n + 1) → ℝ),
    (∀ n i, 0 < s n i) ∧ (∀ n i, s n i < 1) ∧ (∀ n, StrictMono (s n)) ∧ (Refine fun n => round (s n)) ∧ (∀ n i, ∃ j : Fin (k n), s n j.castSucc = t i) ∧ ∀ n : ℕ, (n:ℝ) / (n + 1) < s n (Fin.last (k n)) := by
  classical
  let G : ℕ → Finset ℝ := fun n => Finset.univ.image t ∪ ticks n
  have G0 (n) (x) (hx : x ∈ G n) : 0 < x ∧ x < 1 := by
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h; exact ⟨t0 i, t1 i⟩
    · exact ticks_in h
  have ex (n : ℕ) : ∃ (k : ℕ) (s : Fin (k + 1) → ℝ), (∀ i, 0 < s i) ∧ (∀ i, s i < 1) ∧ StrictMono s ∧ (∀ x ∈ G n, ∃ j : Fin k, s j.castSucc = x) ∧ (n:ℝ) / (n + 1) < s (Fin.last k) := by
    let F := G n
    have up : ∃ u : ℝ, 0 < u ∧ u < 1 ∧ (∀ x ∈ F, x < u) ∧ (n:ℝ) / (n + 1) < u := by
      have q : (n:ℝ) / (n + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have : ∀ᶠ u in 𝓝[<] (1:ℝ), 0 < u ∧ u < 1 ∧ (∀ x ∈ F, x < u) ∧ (n:ℝ) / (n + 1) < u := by
        have a (c : ℝ) (hc : c < 1) : ∀ᶠ u in 𝓝[<] (1:ℝ), c < u := nhdsWithin_le_nhds (Ioi_mem_nhds hc)
        have b : ∀ᶠ u in 𝓝[<] (1:ℝ), ∀ x ∈ F, x < u := F.eventually_all.mpr fun x hx => a x (G0 n x hx).2
        filter_upwards [a 0 one_pos, self_mem_nhdsWithin, b, a _ q] with u h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      exact this.exists
    obtain ⟨u, u0, u1, uF, un⟩ := up
    refine ⟨F.card, Fin.snoc (α := fun _ => ℝ) (grid F) u, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact u0
      · rw [Fin.snoc_castSucc]; exact (G0 n _ (grid_mem F i)).1
    · refine Fin.lastCases ?_ fun i => ?_
      · rw [Fin.snoc_last]; exact u1
      · rw [Fin.snoc_castSucc]; exact (G0 n _ (grid_mem F i)).2
    · refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
      rw [Fin.snoc_castSucc]
      by_cases hi : (i:ℕ) + 1 < F.card
      · have : i.succ = Fin.castSucc ⟨i + 1, hi⟩ := rfl
        rw [this, Fin.snoc_castSucc]; exact grid_mono F (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
      · have : i.succ = Fin.last F.card := Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [this, Fin.snoc_last]; exact uF _ (grid_mem F i)
    · intro x hx
      obtain ⟨j, hj⟩ := grid_onto F hx
      exact ⟨j, by rw [Fin.snoc_castSucc]; exact hj⟩
    · rw [Fin.snoc_last]; exact un
  choose k s h0 h1 hm hG hu using ex
  refine ⟨k, s, h0, h1, hm, ⟨fun n => (round_mono (h0 n) (hm n)).measurable, fun x hx => ?_⟩, fun n i => hG n _ (Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ i))), hu⟩
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  rw [Real.dist_eq]
  exact round_near (h0 n) (hm n) (fun y hy => by
    obtain ⟨j, hj⟩ := hG n y (Finset.mem_union_right _ hy)
    exact ⟨_, hj⟩) hx
end Projection.Gibbs
#print axioms Projection.Gibbs.Fits.finer
#print axioms Projection.Gibbs.exists_grids
