import Pursuit.Scale
import Pursuit.Marked
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! The cost of a step path as a finite sum of log determinants. -/
open MeasureTheory Set Matrix
open scoped MatrixOrder
noncomputable section
namespace Projection.Law
namespace Path
variable {r : ℕ} (p : Path r)

/-- The times, with the value one after the last step. -/
def tm (j : ℕ) : ℝ := if h : j < p.l + 1 then p.s ⟨j, h⟩ else 1
/-- The jumps. -/
def jump (j : ℕ) : Matrix (Fin r) (Fin r) ℝ := if h : j < p.l + 1 then p.inc ⟨j, h⟩ else 0
/-- The complement of the resolvent matrices. -/
def E (j : ℕ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i ∈ Finset.range (p.l + 1), (if i ≤ j then 1 else 1 - p.tm i) • p.jump i

theorem inc_psd (j) : (p.inc j).PosSemidef := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact p.psd
  · exact p.mono i

theorem jump_psd (j) : (p.jump j).PosSemidef := by
  unfold jump; split_ifs
  · exact p.inc_psd _
  · exact PosSemidef.zero

theorem sum_inc : ∑ j, p.inc j = p.q (Fin.last p.l) := by
  have h : ∀ k (hk : k < p.l + 1), ∑ j ∈ Finset.range (k + 1), p.jump j = p.q ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; simp [jump, inc]
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (by omega)]
      have : p.jump (k + 1) = p.q ⟨k + 1, hk⟩ - p.q ⟨k, by omega⟩ := by
        rw [jump, dif_pos hk]
        exact Fin.cases_succ (motive := fun _ => Matrix (Fin r) (Fin r) ℝ) (⟨k, by omega⟩ : Fin p.l)
      rw [this]; abel
  have h2 := h p.l (by omega)
  rw [Finset.sum_range] at h2
  rw [show (Fin.last p.l) = ⟨p.l, by omega⟩ from rfl, ← h2]
  exact Finset.sum_congr rfl fun j _ => by rw [jump, dif_pos j.2]

theorem sum_jump : ∑ j ∈ Finset.range (p.l + 1), p.jump j = p.q (Fin.last p.l) := by
  rw [Finset.sum_range, ← sum_inc]
  exact Finset.sum_congr rfl fun j _ => by rw [jump, dif_pos j.2]

theorem tm_lt {i j : ℕ} (h : i < j) (hj : j < p.l + 1) : p.tm i < p.tm j := by
  rw [tm, tm, dif_pos (h.trans hj), dif_pos hj]; exact p.increasing h

theorem tm_zero : p.tm 0 = 0 := by rw [tm, dif_pos (Nat.succ_pos _)]; exact p.start

theorem tm_le_one (j) : p.tm j ≤ 1 := by
  unfold tm; split_ifs
  · exact (p.below _).le
  · exact le_rfl

theorem tm_nonneg (j) : 0 ≤ p.tm j := by
  unfold tm; split_ifs with h
  · rw [← p.start]; exact p.increasing.monotone (Fin.zero_le _)
  · exact zero_le_one

theorem tm_mono : Monotone p.tm := by
  intro i j h
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  by_cases hj : j < p.l + 1
  · exact (p.tm_lt h hj).le
  · rw [show p.tm j = 1 by rw [tm, dif_neg hj]]; exact p.tm_le_one i

theorem E_last : p.E p.l = ∑ i ∈ Finset.range (p.l + 1), p.jump i :=
  Finset.sum_congr rfl fun i hi => by
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), one_smul]

theorem resolvent : Scale.Steps p.l p.tm p.jump p.E where
  zero := p.tm_zero
  mono j _ := p.tm_mono (Nat.le_succ j)
  pos j hj := by rw [← p.tm_zero]; exact p.tm_lt (Nat.succ_pos j) (by omega)
  one := p.tm_le_one _
  psd := p.jump_psd
  last := by rw [E_last, sum_jump]; exact p.last
  step j hj := by
    rw [E, E, ← Finset.sum_sub_distrib, Finset.sum_eq_single (j + 1)]
    · rw [if_pos le_rfl, if_neg (by omega), ← sub_smul]; congr 1; ring
    · intro i _ hi
      by_cases h : i ≤ j
      · rw [if_pos h, if_pos (by omega), sub_self]
      · rw [if_neg h, if_neg (by omega), sub_self]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  total := p.E_last

theorem part_int {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) :
    ∫ v in t..1, (if s ≤ v then (1:ℝ) else 0) = 1 - max t s := by
  have h : ∀ v, (if s ≤ v then (1:ℝ) else 0) = (Ici s).indicator (fun _ => 1) v := fun v => by
    simp [indicator, mem_Ici]
  simp_rw [h]
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ici]
  have : Ico t 1 ∩ Ici s = Ico (max t s) 1 := by ext v; simp only [mem_inter_iff, mem_Ico, mem_Ici, max_le_iff]; tauto
  rw [this]
  simp [max_le ht hs]

theorem C_eq {t : ℝ} (ht : t ≤ 1) :
    p.C t = 1 - ∑ j, (if p.s j ≤ t then 1 else 1 - p.s j) • p.inc j := by
  rw [C, sub_sub]
  congr 1
  ext a b
  have h1 : ∫ v in t..1, p.at' v a b = ∑ j, (1 - max t (p.s j)) * p.inc j a b := by
    have e (v : ℝ) : p.at' v a b = ∑ j, (if p.s j ≤ v then (1:ℝ) else 0) * p.inc j a b := by
      rw [at', Matrix.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    simp_rw [e]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => by
        rw [intervalIntegral.integral_mul_const, part_int (p.below j).le ht]
    · intro j _
      refine IntervalIntegrable.mul_const ?_ _
      refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun ?_ (Filter.Eventually.of_forall fun v => ?_)
      · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).aestronglyMeasurable
      · show ‖(if p.s j ≤ v then (1:ℝ) else 0)‖ ≤ ‖(1:ℝ)‖
        split_ifs <;> simp
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, h1, at', Matrix.sum_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p.s j ≤ t
  · rw [if_pos h, if_pos h, max_eq_left h, one_smul]; ring
  · rw [if_neg h, if_neg h, max_eq_right (not_le.mp h).le, Matrix.smul_apply, smul_eq_mul]; simp

theorem C_at {t : ℝ} {j : ℕ} (h1 : p.tm j ≤ t) (h2 : t < p.tm (j + 1)) : p.C t = 1 - p.E j := by
  have ht : t ≤ 1 := h2.le.trans (p.tm_le_one _)
  rw [C_eq p ht, E, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : p.jump i = p.inc i := by rw [jump, dif_pos i.2]
  have e2 : p.tm i = p.s i := by rw [tm, dif_pos i.2]
  rw [e1, e2]
  congr 1
  by_cases h : (i:ℕ) ≤ j
  · rw [if_pos h, if_pos]; rw [← e2]; exact (p.tm_mono h).trans h1
  · rw [if_neg h, if_neg]; rw [← e2]; exact not_le.mpr (h2.trans_le (p.tm_mono (by omega)))

theorem tail_int {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) :
    IntervalIntegrable (fun t : ℝ => (if s ≤ t then (1:ℝ) else 0) / t ^ 2) volume 0 1 ∧
    ∫ t in (0:ℝ)..1, (if s ≤ t then (1:ℝ) else 0) / t ^ 2 = 1 / s - 1 := by
  have hc : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (Icc s 1) := fun t ht =>
    (continuousAt_zpow₀ t (-2) (Or.inl (h0.trans_le ht.1).ne')).continuousWithinAt
  have hi : IntegrableOn (fun t : ℝ => t ^ (-2 : ℤ)) (Icc s 1) := hc.integrableOn_Icc
  have e : ∀ t, (if s ≤ t then (1:ℝ) else 0) / t ^ 2 = (Ici s).indicator (fun t : ℝ => t ^ (-2 : ℤ)) t := fun t => by
    by_cases h : s ≤ t
    · rw [if_pos h, indicator_of_mem (mem_Ici.mpr h), _root_.zpow_neg]; simp [one_div]
    · rw [if_neg h, indicator_of_notMem (by simpa using h), zero_div]
  have hs : Ioc (0:ℝ) 1 ∩ Ici s = Icc s 1 := by
    ext t; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h0.trans_le h.1, h.2⟩, h.1⟩⟩
  simp_rw [e]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one, IntegrableOn, integrable_indicator_iff measurableSet_Ici,
      IntegrableOn, Measure.restrict_restrict measurableSet_Ici, inter_comm, hs]
    exact hi
  · rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Ici, hs,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1, integral_zpow (Or.inr ⟨by norm_num, by
        rw [uIcc_of_le h1]; exact fun h => absurd h.1 (not_le.mpr h0)⟩)]
    norm_num
    ring

/-- Twice the cost, as a sum over the jumps. -/
theorem A_eq : 2 * p.A = Scale.cost2 p.l p.tm p.jump p.E 1 := by
  let ℓ (j : ℕ) : ℝ := Real.log (1 - p.E j).det
  have hR := p.resolvent
  have h01 : p.C 0 = 1 - p.E 0 := p.C_at p.tm_zero.le (by
    by_cases h : 0 < p.l
    · exact hR.pos 0 h
    · rw [tm, dif_neg (by omega)]; exact zero_lt_one)
  have hq : p.q 0 = p.jump 0 := by rw [jump, dif_pos (Nat.succ_pos _)]; rfl
  have hint : ∫ t in (0:ℝ)..1, (Real.log (p.C 0).det - Real.log (p.C t).det) / t ^ 2 =
      ∑ i ∈ Finset.range p.l, (ℓ i - ℓ (i + 1)) * (1 / p.tm (i + 1) - 1) := by
    have e : ∀ t ∈ Ioo (0:ℝ) 1, (Real.log (p.C 0).det - Real.log (p.C t).det) / t ^ 2 =
        ∑ i ∈ Finset.range p.l, (ℓ i - ℓ (i + 1)) * ((if p.tm (i + 1) ≤ t then (1:ℝ) else 0) / t ^ 2) := by
      intro t ht
      classical
      have hex : ∃ j, j ≤ p.l ∧ p.tm j ≤ t ∧ t < p.tm (j + 1) := by
        have h0 : p.tm 0 ≤ t := by rw [p.tm_zero]; exact ht.1.le
        refine ⟨Nat.findGreatest (fun j => p.tm j ≤ t) p.l, Nat.findGreatest_le _,
          Nat.findGreatest_spec (P := fun j => p.tm j ≤ t) (Nat.zero_le _) h0, ?_⟩
        by_contra hh
        rw [not_lt] at hh
        by_cases hl : Nat.findGreatest (fun j => p.tm j ≤ t) p.l + 1 ≤ p.l
        · have := Nat.le_findGreatest (P := fun j => p.tm j ≤ t) hl hh
          omega
        · rw [tm, dif_neg (by omega)] at hh; linarith [ht.2]
      obtain ⟨j, hj, h1, h2⟩ := hex
      rw [h01, p.C_at h1 h2]
      have h3 : ∑ i ∈ Finset.range p.l, (ℓ i - ℓ (i + 1)) * ((if p.tm (i + 1) ≤ t then (1:ℝ) else 0) / t ^ 2) =
          ∑ i ∈ Finset.range j, (ℓ i - ℓ (i + 1)) / t ^ 2 := by
        rw [← Finset.sum_subset (Finset.range_mono hj)]
        · refine Finset.sum_congr rfl fun i hi => ?_
          rw [if_pos ((p.tm_mono (Finset.mem_range.mp hi)).trans h1)]; ring
        · intro i _ hi
          rw [if_neg]
          · simp
          · exact not_le.mpr (h2.trans_le (p.tm_mono (by have := Finset.mem_range.not.mp hi; omega)))
      rw [h3, ← Finset.sum_div, Finset.sum_range_sub']
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo e, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [intervalIntegral.integral_const_mul,
        (tail_int (hR.pos i (Finset.mem_range.mp hi)) (p.tm_le_one _)).2]
    · intro i hi
      exact (tail_int (hR.pos i (Finset.mem_range.mp hi)) (p.tm_le_one _)).1.const_mul _
  rw [A, hint, h01, hq, Scale.cost2]
  simp only [one_smul, one_mul]
  have h4 : ∑ i ∈ Finset.range p.l, (ℓ i - ℓ (i + 1)) * (1 / p.tm (i + 1) - 1) =
      ∑ i ∈ Finset.range p.l, (ℓ i - ℓ (i + 1)) / p.tm (i + 1) - (ℓ 0 - ℓ p.l) := by
    rw [← Finset.sum_range_sub' ℓ p.l, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4]
  simp only [ℓ]
  ring
end Path
end Projection.Law
#print axioms Projection.Law.Path.resolvent
#print axioms Projection.Law.Path.A_eq
