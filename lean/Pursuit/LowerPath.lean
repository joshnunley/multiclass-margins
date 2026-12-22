import Pursuit.SpinLow
import Pursuit.StepMatch
/-! **Step paths below a limit path.** The values of a limit path at the levels of a tree give a step
path of the formula. Its price is at most the price of the limit path on the tree, up to an error that
vanishes along finer and finer trees. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Clock.Bulk Projection.Clock
open Projection.Pressure.Direct (Bp source spin)
open Projection.Law (Ev Mt gau chain lm Steps Bdd)
variable {r : ℕ}

theorem code_lt {K : ℕ} {s : Fin (K + 1) → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {i j : ℕ} (h : i < j) (hj : j ≤ K) : code s i < code s j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [code_succ (s := s) ⟨m, by omega⟩]
  rcases i with _ | i
  · exact h0 _
  · rw [code_succ (s := s) ⟨i, by omega⟩]
    exact hm (Fin.mk_lt_mk.mpr (by omega))

section one
variable {K : ℕ} (s : Fin (K + 1) → ℝ) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) {q : ℝ → Mat (Fin r)} (mq : Monotone q) (pq : ∀ x, 0 ≤ q x) (top : ∀ x ∈ Ico (0:ℝ) 1, (1 - q x).PosDef)

/-- The step path with the values at the levels. -/
def sample : Law.Path r where
  l := K
  s j := code s j
  q j := q (code s j)
  start := rfl
  increasing i j h := code_lt h0 hm h (Nat.lt_succ_iff.mp j.2)
  below j := by
    rcases hj : (j:ℕ) with _ | m
    · exact zero_lt_one
    · rw [code_succ (s := s) ⟨m, by have := j.2; omega⟩]; exact h1 _
  psd := nonneg_iff_posSemidef.mp (pq _)
  mono j := nonneg_iff_posSemidef.mp (sub_nonneg.mpr (mq (code_lt h0 hm (Fin.castSucc_lt_succ (i := j)) (Nat.lt_succ_iff.mp j.succ.2)).le))
  last := top _ (by
    rcases hj : ((Fin.last K : Fin (K + 1)) : ℕ) with _ | m
    · exact ⟨le_rfl, zero_lt_one⟩
    · rw [code_succ (s := s) ⟨m, by have := (Fin.last K).2; omega⟩]; exact ⟨(h0 _).le, h1 _⟩)

/-- The values of the step path. -/
theorem sample_at {x : ℝ} (hx : 0 ≤ x) : (sample s h0 h1 hm mq pq top).at' x = q (code s (min (passed s x) K)) := by
  set Q : ℕ → Mat (Fin r) := fun j => q (code s j) with hQ
  have e : (sample s h0 h1 hm mq pq top).at' x = (if (0:ℝ) ≤ x then Q 0 else 0) + ∑ i : Fin K, if code s ((i:ℕ) + 1) ≤ x then Q (i + 1) - Q i else 0 := by
    rw [Law.Path.at']
    exact Fin.sum_univ_succ (n := K) _
  have f (i : Fin K) : (if code s ((i:ℕ) + 1) ≤ x then Q (i + 1) - Q i else 0) = (fun j : ℕ => if j < passed s x then Q (j + 1) - Q j else 0) i := by
    have c : code s ((i:ℕ) + 1) = s i.castSucc := code_succ (s := s) i.castSucc
    have p := passed_iff hm x i.castSucc
    rw [c]
    by_cases h : s i.castSucc ≤ x
    · rw [if_pos h]; exact (if_pos (p.mp h)).symm
    · rw [if_neg h]; exact (if_neg fun q => h (p.mpr q)).symm
  rw [e, if_pos hx, Finset.sum_congr rfl fun i _ => f i, Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < passed s x then Q (j + 1) - Q j else 0) K, ← Finset.sum_filter]
  have g : (Finset.range K).filter (fun j => j < passed s x) = Finset.range (min (passed s x) K) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [g, Finset.sum_range_sub Q, add_sub_cancel]

theorem sample_le {x : ℝ} (hx : 0 ≤ x) : (sample s h0 h1 hm mq pq top).at' x ≤ q x := by
  rw [sample_at s h0 h1 hm mq pq top hx]
  refine mq ((code_mono h0 hm (Set.mem_Iic.mpr ((min_le_left _ _).trans (passed_le s x))) (Set.mem_Iic.mpr (passed_le s x)) (min_le_left _ _)).trans ?_)
  exact (round_cell h0 hm hx).2.1

theorem sample_round {x : ℝ} (hx : 0 ≤ x) (h : passed s x < K + 1) : (sample s h0 h1 hm mq pq top).at' x = q (round s x) := by
  rw [sample_at s h0 h1 hm mq pq top hx, min_eq_left (Nat.lt_succ_iff.mp h)]; rfl

/-- **The row term of the step path.** -/
theorem sample_row {B : Fin (K + 2) → Mt r} (hB : ∀ d ≤ K + 1, trail B d = onto s q d) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : Pot Y (Fin r)) :
    ∫ y, chain (sample s h0 h1 hm mq pq top).steps (fun v : Ev r => h.f y v.ofLp) 0 ∂ν ≤ cellOf ν s h (fun α l β => B l α β) + 2 * (1 - s (Fin.last K)) * h.b := by
  refine (cell_near (sample s h0 h1 hm mq pq top) h0 hm (fun d hd => ?_) (fun j => ⟨j, ?_⟩) h1 ν h).2
  · rw [hB d hd]
    unfold onto
    split_ifs with hk
    · have c : 0 ≤ code s d := by
        rcases d with _ | d
        · exact le_rfl
        · rw [code_succ (s := s) ⟨d, by omega⟩]; exact (h0 _).le
      rw [sample_at s h0 h1 hm mq pq top c, passed_code h0 hm (by omega), min_eq_left (by omega)]
    · rfl
  · exact (code_succ (s := s) j.castSucc).symm
end one

/-- **A step path for each tree.** -/
theorem exists_sample {k : ℕ} (s : Fin k → ℝ) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) {q : ℝ → Mat (Fin r)} (mq : Monotone q) (pq : ∀ x, 0 ≤ q x) (top : ∀ x ∈ Ico (0:ℝ) 1, (1 - q x).PosDef)
    {B : Fin (k + 1) → Mt r} (hB : ∀ d ≤ k, trail B d = onto s q d) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : Pot Y (Fin r)) :
    ∃ p : Law.Path r, (∀ x, 0 ≤ x → p.at' x ≤ q x) ∧ ∀ x, 0 ≤ x → passed s x < k → p.at' x = q (round s x) ∧
      ∫ y, chain p.steps (fun v : Ev r => h.f y v.ofLp) 0 ∂ν ≤ cellOf ν s h (fun α l β => B l α β) + 2 * (1 - x) * h.b := by
  rcases k with _ | K
  · refine ⟨Law.Path.trivial r, fun x _ => ?_, fun x _ hk => absurd hk (Nat.not_lt_zero _)⟩
    have e : (Law.Path.trivial r).at' x = 0 := Finset.sum_eq_zero fun j _ => by
      have : (Law.Path.trivial r).inc j = 0 := by
        obtain ⟨j, hj⟩ := j
        have : j = 0 := by have : j < 0 + 1 := hj; omega
        subst this; rfl
      rw [this, ite_self]
    rw [e]; exact pq x
  · refine ⟨sample s h0 h1 hm mq pq top, fun x hx => sample_le s h0 h1 hm mq pq top hx, fun x hx hk => ⟨sample_round s h0 h1 hm mq pq top hx hk, (sample_row s h0 h1 hm mq pq top hB ν h).trans ?_⟩⟩
    have l : x < s (Fin.last K) := by
      by_contra hn
      have := (passed_iff hm x (Fin.last K)).mp (not_lt.mp hn)
      rw [Fin.val_last] at this; omega
    have := mul_le_mul_of_nonneg_right l.le h.b0
    linarith

/-- **The price of the limit path is at least the infimum of the formula.** -/
theorem price_low {a q : ℝ → Mat (Fin r)} {L : Mat (Fin r)} (y : Direct.Pair a q L) (mq : Monotone q) (pq : ∀ x, 0 ≤ q x) (cq : ∀ x, q x ≤ 1) {k : ℕ → ℕ} {s : ∀ n, Fin (k n) → ℝ} (h0 : ∀ n i, 0 < s n i) (h1 : ∀ n i, s n i < 1)
    (hm : ∀ n, StrictMono (s n)) (near : Refine fun n => round (s n)) (nt : ∀ x ∈ Ico (0:ℝ) 1, ∀ᶠ n in atTop, passed (s n) x < k n) {C : ∀ n, Fin (k n + 1) → Mat (Fin r)} (hC : ∀ n, ∀ d ≤ k n, trail (C n) d = onto (s n) q d)
    {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : Pot Y (Fin r)) {α : ℝ} (hα : 0 ≤ α) {I : ℝ} (hI : ∀ p : Law.Path r, I ≤ h.price ν α p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, I - ε ≤ spin q + α * cellOf ν (s n) h (fun α l β => C n l α β) := by
  obtain ⟨c, c0, low⟩ := pair_low y
  have top (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : (1 - q x).PosDef := by
    let _ : OrderClosedTopology (Mat (Fin r)) := cone_closed
    have t : (1 - x) • q x ≤ tail q x := by
      have he : (∫ _ in Ioc x 1, q x) = (1 - x) • q x := by rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (by linarith [hx.2])]
      rw [← he]
      refine integral_mono_ae (integrable_const _) (y.hq.int.mono_set (Ioc_subset_Ioc_left hx.1)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mq ht.1.le
    have e : c • (1 : Mat (Fin r)) ≤ 1 - q x := by
      refine (low x hx).trans ?_
      have : (1 : Mat (Fin r)) - q x = 1 - (1 - x) • q x - x • q x := by rw [sub_smul, one_smul]; abel
      rw [this]
      exact sub_le_sub_right (sub_le_sub_left t 1) _
    have := (PosDef.one.smul c0).add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr e))
    rwa [add_sub_cancel] at this
  choose p hp hp' using fun n => exists_sample (s n) (h0 n) (h1 n) (hm n) mq pq top (hC n) ν h
  have lim (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) (cx : ContinuousAt q x) : Tendsto (fun n => (p n).at' x) atTop (𝓝 (q x)) := by
    refine (cx.tendsto.comp (near.shrink x hx)).congr' ?_
    filter_upwards [nt x hx] with n hn
    exact (hp' n x hx.1 hn).1.symm
  have z0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have lim0 : Tendsto (fun n => (p n).at' 0) atTop (𝓝 (q 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [nt 0 z0] with n hn
    have e : round (s n) 0 = 0 := by
      have g := (round_cell (h0 n) (hm n) (le_refl (0:ℝ)))
      exact le_antisymm g.2.1 (g.2.2 0 (Nat.zero_le _) le_rfl)
    rw [(hp' n 0 le_rfl hn).1, e]
  have cont : ∀ᵐ x ∂uniform, ContinuousAt q x := by
    let _ : MeasurableSpace (Mat (Fin r)) := borel _
    have _ : BorelSpace (Mat (Fin r)) := ⟨rfl⟩
    have _ : SecondCountableTopology (Mat (Fin r)) := inferInstance
    exact path_cont mq pq
  have S := spin_low y.hq mq y.rq cq c0 low (fun n => path_path (p n)) (fun n => at_mono (p n)) (fun n => path_right (p n)) (fun n => at_pos (p n)) (fun n x hx => hp n x hx.1) lim0
    (by filter_upwards [cont, inside] with x cx hx; exact lim x hx cx) (half_pos hε)
  set D : ℝ := 4 * (α + 1) * (h.b + 1) with hD
  have b0 := h.b0
  have D0 : 0 < D := by positivity
  set x : ℝ := max 0 (1 - ε / D) with hx
  have x1 : x ∈ Ico (0:ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (sub_lt_self _ (div_pos hε D0))⟩
  have x2 : 1 - x ≤ ε / D := by have := le_max_right 0 (1 - ε / D); rw [← hx] at this; linarith
  filter_upwards [S, nt x x1] with n h1 h2
  have h3 := (hp' n x x1.1 h2).2
  have h4 := hI (p n)
  rw [path_spin] at h1
  rw [Pot.price] at h4
  have e : α * (2 * (1 - x) * h.b) ≤ ε / 2 := by
    have a : (1 - x) * D ≤ ε := (le_div_iff₀ D0).mp x2
    have x3 : 0 ≤ 1 - x := by linarith [x1.2]
    have m : α * h.b ≤ (α + 1) * (h.b + 1) := by nlinarith
    have := mul_le_mul_of_nonneg_left m x3
    rw [hD] at a
    nlinarith
  have f := mul_le_mul_of_nonneg_left h3 hα
  rw [mul_add] at f
  linarith
end Projection.Gibbs
#print axioms Projection.Gibbs.sample_row
#print axioms Projection.Gibbs.price_low
