import Pursuit.Climb
import Pursuit.PriceCost
import Pursuit.PathCost
/-! **Sums over the levels of a tree as integrals over the time.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered Projection.Observation Projection.Pressure Projection.Pressure.Direct

section sums
variable {k : ℕ} {s : Fin k → ℝ}

theorem code_succ (i : Fin k) : code s (i + 1) = s i := by simp only [code, extend, dif_pos i.2]

variable (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s)

include hm in
/-- The value at a level by its increments. -/
theorem round_split (G : ℝ → ℝ) (x : ℝ) : G (round s x) - G 0 = ∑ i : Fin k, (G (code s (i + 1)) - G (code s i)) * if s i ≤ x then 1 else 0 := by
  have e (i : Fin k) : ((G (code s (i + 1)) - G (code s i)) * if s i ≤ x then (1:ℝ) else 0) = (fun j : ℕ => if j < passed s x then G (code s (j + 1)) - G (code s j) else 0) i := by
    by_cases h : s i ≤ x
    · rw [if_pos h, mul_one]; simp only; rw [if_pos ((passed_iff hm x i).mp h)]
    · rw [if_neg h, mul_zero]; simp only; rw [if_neg fun q => h ((passed_iff hm x i).mpr q)]
  rw [Finset.sum_congr rfl fun i _ => e i, Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < passed s x then G (code s (j + 1)) - G (code s j) else 0) k, ← Finset.sum_filter]
  have f : (Finset.range k).filter (fun j => j < passed s x) = Finset.range (passed s x) := by
    ext j; have := passed_le s x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [f, Finset.sum_range_sub fun j => G (code s j)]
  rfl

include h0 h1 hm in
/-- **The sum over the levels.** -/
theorem level_sum {G : ℝ → ℝ} (hG : ∀ x ∈ Ico (0:ℝ) 1, G x = G (round s x)) :
    ∑ i : Fin k, (G (code s (i + 1)) - G (code s i)) / s i = ∫ x, (G x - G 0) / x ^ 2 ∂uniform + (G (code s k) - G 0) := by
  have u : uniform = volume.restrict (Ioc (0:ℝ) 1) := rfl
  have t (i : Fin k) := Projection.Law.Path.tail_int (h0 i) (h1 i).le
  have ii (i : Fin k) : Integrable (fun x : ℝ => (G (code s (i + 1)) - G (code s i)) * ((if s i ≤ x then (1:ℝ) else 0) / x ^ 2)) uniform := by
    rw [u]; exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (t i).1).const_mul _
  have a : ∫ x, (G x - G 0) / x ^ 2 ∂uniform = ∑ i : Fin k, (G (code s (i + 1)) - G (code s i)) * (1 / s i - 1) := by
    have b : ∫ x, (G x - G 0) / x ^ 2 ∂uniform = ∫ x, ∑ i : Fin k, (G (code s (i + 1)) - G (code s i)) * ((if s i ≤ x then (1:ℝ) else 0) / x ^ 2) ∂uniform := by
      refine integral_congr_ae ?_
      filter_upwards [inside] with x hx
      rw [hG x hx, round_split hm, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [b, integral_finsetSum _ fun i _ => ii i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, u, ← intervalIntegral.integral_of_le zero_le_one, (t i).2]
  have c : G (code s k) - G 0 = ∑ i : Fin k, (G (code s (i + 1)) - G (code s i)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (code s (j + 1)) - G (code s j)) k, Finset.sum_range_sub fun j => G (code s j)]; rfl
  rw [a, c, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring
end sums

variable {r : Type} [Fintype r] [DecidableEq r] {a : ℝ → Mat r} {L : Mat r}

/-- A path that is constant between the levels of a tree. -/
structure Fits {k : ℕ} (s : Fin k → ℝ) (a : ℝ → Mat r) : Prop where
  h0 : ∀ i, 0 < s i
  h1 : ∀ i, s i < 1
  hm : StrictMono s
  eq : ∀ x ∈ Ico (0:ℝ) 1, a x = a (round s x)

namespace Fits
variable {k : ℕ} {s : Fin k → ℝ} (h : Fits s a)
include h

theorem code_in (d : ℕ) (hd : d ≤ k) : code s d ∈ Ico (0:ℝ) 1 := by
  rcases d with _ | d
  · exact ⟨le_rfl, zero_lt_one⟩
  · rw [show code s (d + 1) = s ⟨d, hd⟩ from code_succ (s := s) ⟨d, hd⟩]
    exact ⟨(h.h0 _).le, h.h1 _⟩

theorem round_code {d : ℕ} (hd : d ≤ k) : round s (code s d) = code s d := by rw [round, passed_code h.h0 h.hm hd]

/-- Between two levels. -/
theorem const (d : ℕ) (hd : d ≤ k) {x : ℝ} (hx : code s d ≤ x) (hn : ∀ hk : d < k, x < s ⟨d, hk⟩) : round s x = code s d := by
  have p : passed s x = d := by
    refine le_antisymm ?_ ?_
    · by_contra hc
      have hk : d < k := (not_le.mp hc).trans_le (passed_le s x)
      exact absurd ((passed_iff h.hm x ⟨d, hk⟩).mpr (not_le.mp hc)) (not_le.mpr (hn hk))
    · have := passed_mono s hx
      rwa [passed_code h.h0 h.hm hd] at this
  rw [round, p]

theorem head_step {d : ℕ} (hd : d ≤ k) {x : ℝ} (hx : code s d ≤ x) (hx1 : x ≤ 1) (hn : ∀ hk : d < k, x ≤ s ⟨d, hk⟩) : ∫ t in (code s d)..x, a t = (x - code s d) • a (code s d) := by
  have e : ∫ t in (code s d)..x, a t = ∫ _ in (code s d)..x, a (code s d) := by
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hx, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have t1 : t < 1 := ht.2.trans_le hx1
    rw [h.eq t ⟨(h.code_in d hd).1.trans ht.1.le, t1⟩, h.const d hd ht.1.le fun hk => ht.2.trans_le (hn hk)]
  rw [e, intervalIntegral.integral_const]

theorem int_step {d : ℕ} (hd : d ≤ k) {x : ℝ} (hx : code s d ≤ x) (hx1 : x ≤ 1) (hn : ∀ hk : d < k, x ≤ s ⟨d, hk⟩) : IntervalIntegrable a volume (code s d) x := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hx]
  refine (integrableOn_const (C := a (code s d)) (by simp)).congr_fun (fun t ht => ?_) measurableSet_Ioo
  have t1 : t < 1 := ht.2.trans_le hx1
  rw [h.eq t ⟨(h.code_in d hd).1.trans ht.1.le, t1⟩, h.const d hd ht.1.le fun hk => ht.2.trans_le (hn hk)]

theorem head_add {d : ℕ} (hd : d ≤ k) {x : ℝ} (hx : code s d ≤ x) (hx1 : x ≤ 1) (hn : ∀ hk : d < k, x ≤ s ⟨d, hk⟩) (i : IntervalIntegrable a volume 0 (code s d)) :
    head a x = head a (code s d) + (x - code s d) • a (code s d) := by
  have c0 := (h.code_in d hd).1
  rw [← h.head_step hd hx hx1 hn, head, head, ← intervalIntegral.integral_of_le c0, ← intervalIntegral.integral_of_le (c0.trans hx)]
  exact (intervalIntegral.integral_add_adjacent_intervals i (h.int_step hd hx hx1 hn)).symm

theorem code_le_succ (i : Fin k) : code s i ≤ code s (i + 1) := code_mono h.h0 h.hm (Set.mem_Iic.mpr i.2.le) (Set.mem_Iic.mpr i.2) (Nat.le_succ _)

theorem int_code (d : ℕ) (hd : d ≤ k) : IntervalIntegrable a volume 0 (code s d) := by
  induction d with
  | zero => exact IntervalIntegrable.refl
  | succ d ih =>
    refine (ih (by omega)).trans (h.int_step (by omega) (h.code_le_succ ⟨d, hd⟩) (h.code_in _ hd).2.le fun hk => ?_)
    exact (code_succ (s := s) ⟨d, hk⟩).le

/-- **The matrices at the levels.** -/
theorem bp_step (i : Fin k) : Bp a L (code s (i + 1)) = Bp a L (code s i) + s i • (a (code s (i + 1)) - a (code s i)) := by
  have hi := i.2.le
  have f := h.head_add hi (h.code_le_succ i) (h.code_in _ i.2).2.le (fun _ => (code_succ i).le) (h.int_code _ hi)
  rw [Bp, Bp, f, code_succ i]
  simp only [smul_sub, sub_smul]; abel

theorem bp_round {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : Bp a L x = Bp a L (round s x) := by
  set d := passed s x with hd
  have dk : d ≤ k := passed_le s x
  have rx : round s x ≤ x := (round_cell h.h0 h.hm hx.1).2.1
  have e : round s x = code s d := rfl
  rw [e] at rx ⊢
  have hn (hk : d < k) : x ≤ s ⟨d, hk⟩ := by
    by_contra hc
    have := (passed_iff h.hm x ⟨d, hk⟩).mp (not_le.mp hc).le
    simp only [← hd] at this; omega
  have f := h.head_add dk rx hx.2.le hn (h.int_code _ dk)
  rw [Bp, Bp, f, h.eq x hx, e]
  simp only [sub_smul]; abel

/-- The matrix at the last level. -/
theorem bp_top : Bp a L (code s k) = L + a (code s k) - head a 1 := by
  have c := h.code_in k le_rfl
  have hn (hk : k < k) : (1:ℝ) ≤ s ⟨k, hk⟩ := absurd hk (lt_irrefl k)
  have f := h.head_add le_rfl c.2.le le_rfl hn (h.int_code _ le_rfl)
  rw [Bp, f, sub_smul, one_smul]; abel

/-- The last value does not depend on the tree. -/
theorem last_eq {k' : ℕ} {s' : Fin k' → ℝ} (h' : Fits s' a) : a (code s k) = a (code s' k') := by
  have c := h.code_in k le_rfl
  have c' := h'.code_in k' le_rfl
  set x := max (code s k) (code s' k') with hx
  have x1 : x < 1 := max_lt c.2 c'.2
  have xi : x ∈ Ico (0:ℝ) 1 := ⟨c.1.trans (le_max_left _ _), x1⟩
  have a1 := h.eq x xi
  have a2 := h'.eq x xi
  rw [h.const k le_rfl (le_max_left _ _) fun hk => absurd hk (lt_irrefl k)] at a1
  rw [h'.const k' le_rfl (le_max_right _ _) fun hk => absurd hk (lt_irrefl k')] at a2
  rw [← a1, a2]
end Fits
end Projection.Gibbs
#print axioms Projection.Gibbs.level_sum
#print axioms Projection.Gibbs.Fits.bp_step
#print axioms Projection.Gibbs.Fits.bp_round
#print axioms Projection.Gibbs.Fits.last_eq
