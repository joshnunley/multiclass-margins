import Pursuit.Rig
import Pursuit.TrackAvg
import Pursuit.PriceOrder
/-! **Paths on a tree.** An increasing function on the levels of a tree is the covariance of Gaussian
increments along its branches. The values of a function of the time at the levels are recovered
from the time, since the time determines the level. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered

section levels
variable {k : ℕ} {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s)
include h0 hm

/-- The time of a level determines the level. -/
theorem passed_code {d : ℕ} (hd : d ≤ k) : passed s (code s d) = d := by
  have g := passed_iff hm (s := s)
  rcases d with _ | j
  · by_contra hn
    have p : 0 < passed s (code s 0) := Nat.pos_of_ne_zero hn
    have hk : 0 < k := p.trans_le (passed_le s _)
    have := (g (code s 0) ⟨0, hk⟩).mpr p
    exact absurd (h0 _) (not_lt.mpr this)
  · have hj : j < k := hd
    have e : code s (j + 1) = s ⟨j, hj⟩ := by simp only [code, extend, dif_pos hj]
    rw [e]
    refine le_antisymm ?_ ?_
    · by_contra hn
      have q : j + 1 < passed s (s ⟨j, hj⟩) := not_le.mp hn
      have hk : j + 1 < k := q.trans_le (passed_le s _)
      have := (g (s ⟨j, hj⟩) ⟨j + 1, hk⟩).mpr q
      have l : s ⟨j, hj⟩ < s ⟨j + 1, hk⟩ := hm (by simp)
      linarith
    · exact (g (s ⟨j, hj⟩) ⟨j, hj⟩).mp le_rfl

omit h0 in
theorem passed_last (hk : 0 < k) (x : ℝ) : passed s x = k ↔ s ⟨k - 1, by omega⟩ ≤ x := by
  rw [passed_iff hm]
  have := passed_le s x
  change _ ↔ k - 1 < _
  omega
end levels

variable {r : Type} [Fintype r] {k : ℕ}

theorem trail_succ (B : Fin (k + 1) → Mat r) {d : ℕ} (hd : d < k) : trail B (d + 1) = trail B d + B ⟨d + 1, by omega⟩ * (B ⟨d + 1, by omega⟩)ᵀ := by
  have e (l : Fin (k + 1)) : (if (l:ℕ) ≤ d + 1 then B l * (B l)ᵀ else 0) = (if (l:ℕ) ≤ d then B l * (B l)ᵀ else 0) + if l = ⟨d + 1, by omega⟩ then B l * (B l)ᵀ else 0 := by
    rcases lt_trichotomy (l:ℕ) (d + 1) with h | h | h
    · rw [if_pos (by omega), if_pos (by omega), if_neg (fun e => by rw [e] at h; simp at h), add_zero]
    · rw [if_pos (by omega), if_neg (by omega), if_pos (Fin.ext h), zero_add]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (fun e => by rw [e] at h; simp at h), add_zero]
  rw [trail, Finset.sum_congr rfl fun l _ => e l, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  rfl

theorem trail_first (B : Fin (k + 1) → Mat r) : trail B 0 = B 0 * (B 0)ᵀ := by
  have e (l : Fin (k + 1)) : (if (l:ℕ) ≤ 0 then B l * (B l)ᵀ else 0) = if l = 0 then B l * (B l)ᵀ else 0 := by
    by_cases h : l = 0
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h (Fin.ext (Nat.le_zero.mp e)))]
  rw [trail, Finset.sum_congr rfl fun l _ => e l, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

variable [DecidableEq r]

theorem root_mul {A : Mat r} (h : 0 ≤ A) : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
  have e : (CFC.sqrt A)ᵀ = CFC.sqrt A := by simpa using (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  rw [e, CFC.sqrt_mul_sqrt_self A h]

/-- The increments of an increasing function. -/
def rise (c : ℕ → Mat r) : ℕ → Mat r
  | 0 => c 0
  | d + 1 => c (d + 1) - c d

/-- **Every increasing function is the covariance of increments.** -/
theorem ascend {c : ℕ → Mat r} (h0 : 0 ≤ c 0) (hm : ∀ d < k, c d ≤ c (d + 1)) : ∃ C : Fin (k + 1) → Mat r, ∀ d ≤ k, trail C d = c d := by
  refine ⟨fun l => CFC.sqrt (rise c l), fun d hd => ?_⟩
  induction d with
  | zero => rw [trail_first]; exact root_mul h0
  | succ d ih =>
    rw [trail_succ _ hd, ih (by omega)]
    change c d + CFC.sqrt (c (d + 1) - c d) * (CFC.sqrt (c (d + 1) - c d))ᵀ = _
    rw [root_mul (sub_nonneg.mpr (hm d hd)), add_sub_cancel]

/-- The values of a path at the levels, with the identity at the top. -/
def onto {k : ℕ} (s : Fin k → ℝ) (β : ℝ → Mat r) (d : ℕ) : Mat r := if d < k then β (code s d) else 1

/-- **A path as the covariance along the branches.** -/
theorem climb_path {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {β : ℝ → Mat r} (p : ∀ x, 0 ≤ β x) (m : Monotone β) (o : ∀ x, β x ≤ 1) :
    ∃ C : Fin (k + 1) → Mat r, (∀ d ≤ k, trail C d = onto s β d) ∧ ∑ l, C l * (C l)ᵀ = 1 := by
  have z : (0 : Mat r) ≤ 1 := zero_le_one
  obtain ⟨C, hC⟩ := ascend (k := k) (c := onto s β) (by unfold onto; split_ifs; exacts [p _, z]) fun d hd => by
    rw [onto, if_pos hd, onto]
    split_ifs with h
    · exact m (code_mono h0 hm (Set.mem_Iic.mpr hd.le) (Set.mem_Iic.mpr h.le) (Nat.le_succ d))
    · exact o _
  refine ⟨C, hC, ?_⟩
  rw [← trail_top, hC k le_rfl, onto, if_neg (lt_irrefl k)]

/-- **The data of an interpolating system from two paths.** -/
theorem exists_rig {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {β a : ℝ → Mat r} (p : ∀ x, 0 ≤ β x) (m : Monotone β) (o : ∀ x, β x ≤ 1) (pa : ∀ x, 0 ≤ a x) (ma : Monotone a) :
    ∃ P : Rig r k, (∀ d ≤ k, trail P.B d = onto s β d) ∧ ∀ d ≤ k, trail P.A d = a (code s d) := by
  obtain ⟨B, h1, h2⟩ := climb_path h0 hm p m o
  obtain ⟨A, h3⟩ := ascend (k := k) (c := fun d => a (code s d)) (pa _) fun d hd => ma (code_mono h0 hm (Set.mem_Iic.mpr (Nat.le_of_lt hd)) (Set.mem_Iic.mpr hd) (Nat.le_succ d))
  exact ⟨⟨B, A, h2⟩, h1, h3⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.ascend
#print axioms Projection.Gibbs.exists_rig
