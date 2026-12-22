import Pursuit.Compare
import Pursuit.LogDet
import Pursuit.PathCost
/-! The budget of the schedule drawn from a step path at an inverse temperature. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

namespace Sched
variable (S : Sched r)

theorem inv_nat (k : ℕ) : S.inv k = S.final + ∑ i ∈ Finset.range S.m, if i < k then 0 else S.lam i • S.a i := by
  rw [inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · have : (i:ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [part_of_ge (by linarith)]; simp
  · have : (k:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
    rw [part_of_le (by linarith)]; simp

/-- The part of the budget spent on a segment. -/
def spend (j : ℕ) : ℝ := ∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j).trace

theorem spend_eq {j : ℕ} (hj : j < S.m) :
    S.spend j = ∫ x in (0:ℝ)..1, ((S.inv ((j + 1 : ℕ) : ℝ) + x • (S.lam j • S.a j))⁻¹ * S.a j).trace := by
  have h := intervalIntegral.integral_comp_sub_left (a := (j:ℝ)) (b := j + 1)
    (fun x : ℝ => ((S.inv ((j + 1 : ℕ) : ℝ) + x • (S.lam j • S.a j))⁻¹ * S.a j).trace) ((j:ℝ) + 1)
  rw [sub_self, add_sub_cancel_left] at h
  rw [← h, spend]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le (by linarith)] at ht
  have h1 := S.inv_segment hj ht.1 ht.2 (t := (j:ℝ) + 1) (by linarith) le_rfl
  have h2 : S.inv t = S.inv ((j + 1 : ℕ) : ℝ) + ((j:ℝ) + 1 - t) • (S.lam j • S.a j) := by
    push_cast
    rw [smul_smul, mul_comm, ← h1]; abel
  simp only [price, h2]

theorem spend_zero {j : ℕ} (hj : j < S.m) (h : S.lam j = 0) : S.spend j = ((S.inv ((j + 1 : ℕ) : ℝ))⁻¹ * S.a j).trace := by
  rw [S.spend_eq hj, h]; simp

theorem inv_step {j : ℕ} (hj : j < S.m) : S.inv ((j + 1 : ℕ) : ℝ) + S.lam j • S.a j = S.inv j := by
  have h1 := S.inv_segment hj (s := j) (t := (j:ℝ) + 1) le_rfl (by linarith) (by linarith) le_rfl
  rw [add_sub_cancel_left, mul_one] at h1
  push_cast
  rw [← h1]; abel

theorem spend_pos {j : ℕ} (hj : j < S.m) (h : 0 < S.lam j) :
    S.spend j = (Real.log (S.inv j).det - Real.log (S.inv ((j + 1 : ℕ) : ℝ)).det) / S.lam j := by
  have h1 := Scale.price_line (X := S.inv ((j + 1 : ℕ) : ℝ)) (Y := S.lam j • S.a j) fun t ht =>
    (S.inv_pos _).add_posSemidef (((S.psd j).smul (S.nonneg j)).smul ht.1)
  rw [S.inv_step hj] at h1
  rw [← h1, S.spend_eq hj, eq_div_iff h.ne', mul_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
end Sched

namespace Path
variable (p : Path r)

theorem jump_out {j : ℕ} (h : p.l < j) : p.jump j = 0 := by rw [jump, dif_neg (by omega)]
theorem tm_out {j : ℕ} (h : p.l < j) : p.tm j = 1 := by rw [tm, dif_neg (by omega)]

/-- The schedule of a step path at inverse temperature `β`. -/
def sched {β : ℝ} (hβ : 0 < β) : Sched r where
  m := p.l + 2
  a j := p.jump j + if j = p.l + 1 then 1 - p.q (Fin.last p.l) else 0
  lam j := β * p.tm j
  final := β⁻¹ • 1
  psd j := by
    refine (p.jump_psd j).add ?_
    split_ifs
    · exact p.last.posSemidef
    · exact PosSemidef.zero
  sum := by
    rw [Finset.sum_add_distrib, Finset.sum_range_succ, p.jump_out (Nat.lt_succ_self _), p.sum_jump,
      Finset.sum_ite_eq' (Finset.range (p.l + 2)), if_pos (Finset.mem_range.mpr (by omega))]
    abel
  nonneg j := mul_nonneg hβ.le (p.tm_nonneg j)
  mono := fun _ _ h => mul_le_mul_of_nonneg_left (p.tm_mono h) hβ.le
  pos := PosDef.one.smul (inv_pos.mpr hβ)

theorem one_sub_E (j : ℕ) : 1 - p.E j = (1 - p.q (Fin.last p.l)) +
    ∑ i ∈ Finset.range (p.l + 1), if i ≤ j then 0 else p.tm i • p.jump i := by
  have h : p.E j + ∑ i ∈ Finset.range (p.l + 1), (if i ≤ j then 0 else p.tm i • p.jump i) = p.q (Fin.last p.l) := by
    rw [← p.sum_jump, E, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · simp
    · module
  rw [← h]; abel

variable {β : ℝ} (hβ : 0 < β)

theorem sched_inv (j : ℕ) (hj : j ≤ p.l) : (p.sched hβ).inv ((j + 1 : ℕ) : ℝ) = β • (1 - p.E j) + β⁻¹ • 1 := by
  rw [Sched.inv_nat, p.one_sub_E j]
  show β⁻¹ • 1 + ∑ i ∈ Finset.range (p.l + 2), (if i < j + 1 then 0 else (β * p.tm i) •
    (p.jump i + if i = p.l + 1 then 1 - p.q (Fin.last p.l) else 0)) = _
  rw [Finset.sum_range_succ, if_neg (by omega), p.jump_out (Nat.lt_succ_self _), p.tm_out (Nat.lt_succ_self _), if_pos rfl,
    zero_add, mul_one, smul_add, Finset.smul_sum]
  have : ∑ i ∈ Finset.range (p.l + 1), (if i < j + 1 then 0 else (β * p.tm i) •
      (p.jump i + if i = p.l + 1 then 1 - p.q (Fin.last p.l) else 0)) =
      ∑ i ∈ Finset.range (p.l + 1), β • (if i ≤ j then 0 else p.tm i • p.jump i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    by_cases h : i ≤ j
    · rw [if_pos (by omega), if_pos h, smul_zero]
    · rw [if_neg (by omega), if_neg h, if_neg (by omega), add_zero, smul_smul]
  rw [this]; abel

/-- The scale at which the frame cost is evaluated. -/
def sc (β : ℝ) : ℝ := β ^ 2 / (β ^ 2 + 1)

include hβ in
theorem sc_mem : 0 < sc β ∧ sc β ≤ 1 := by
  unfold sc
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem sched_inv' (j : ℕ) (hj : j ≤ p.l) :
    (p.sched hβ).inv ((j + 1 : ℕ) : ℝ) = (β + β⁻¹) • (1 - sc β • p.E j) := by
  have h1 : (β + β⁻¹) * sc β = β := by unfold sc; field_simp
  have h2 : (β + β⁻¹) • (1 - sc β • p.E j) = (β + β⁻¹) • (1 : Matrix (Fin r) (Fin r) ℝ) - ((β + β⁻¹) * sc β) • p.E j := by module
  rw [p.sched_inv hβ j hj, h2, h1]; module

theorem log_det_smul {c : ℝ} (hc : 0 < c) {M : Matrix (Fin r) (Fin r) ℝ} (hM : M.PosDef) :
    Real.log (c • M).det = r * Real.log c + Real.log M.det := by
  rw [det_smul, Fintype.card_fin, Real.log_mul (pow_pos hc r).ne' hM.det_pos.ne', Real.log_pow]

/-- The budget of the schedule. -/
theorem sched_budget : (p.sched hβ).budget =
    β⁻¹ * (Scale.cost2 p.l p.tm p.jump p.E (sc β) + r * Real.log (1 + β ^ 2)) := by
  obtain ⟨hs0, hs1⟩ := sc_mem hβ
  have hR := p.resolvent
  have hc : 0 < β + β⁻¹ := by positivity
  have hpd (j) (hj : j ≤ p.l) := hR.posDef hj hs0 hs1
  set S := p.sched hβ with hS
  have hm : S.m = p.l + 2 := rfl
  have hinv (j) (hj : j ≤ p.l) : S.inv ((j + 1 : ℕ) : ℝ) = (β + β⁻¹) • (1 - sc β • p.E j) := p.sched_inv' hβ j hj
  have ha (j) (hj : j ≤ p.l) : S.a j = p.jump j := by
    show p.jump j + (if j = p.l + 1 then _ else 0) = _
    rw [if_neg (by omega), add_zero]
  have hl (j) : S.lam j = β * p.tm j := rfl
  have e0 : S.spend 0 = β⁻¹ * (sc β * ((1 - sc β • p.E 0)⁻¹ * p.jump 0).trace) := by
    rw [S.spend_zero (by omega) (by rw [hl, p.tm_zero, mul_zero]), hinv 0 (Nat.zero_le _), ha 0 (Nat.zero_le _)]
    have : ((β + β⁻¹) • (1 - sc β • p.E 0))⁻¹ = (β + β⁻¹)⁻¹ • (1 - sc β • p.E 0)⁻¹ := by
      apply inv_eq_right_inv
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc.ne', one_smul,
        mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hpd 0 (Nat.zero_le _)).isUnit)]
    rw [this, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc]
    congr 1
    unfold sc; field_simp
  have e1 (j) (hj : j < p.l) : S.spend (j + 1) = β⁻¹ * ((Real.log (1 - sc β • p.E j).det -
      Real.log (1 - sc β • p.E (j + 1)).det) / p.tm (j + 1)) := by
    have ht : 0 < p.tm (j + 1) := hR.pos j hj
    rw [S.spend_pos (by omega) (by rw [hl]; positivity), hinv j hj.le, hinv (j + 1) hj, log_det_smul hc (hpd j hj.le),
      log_det_smul hc (hpd (j + 1) hj), hl]
    field_simp
    ring
  have e2 : S.spend (p.l + 1) = β⁻¹ * (Real.log (1 - sc β • p.E p.l).det + r * Real.log (1 + β ^ 2)) := by
    have h1 : S.inv ((p.l + 1 + 1 : ℕ) : ℝ) = β⁻¹ • 1 := by
      rw [Sched.inv_nat, Finset.sum_eq_zero fun i hi => ?_, add_zero]
      · rfl
      · rw [if_pos]; have := Finset.mem_range.mp hi; omega
    have h2 : S.lam (p.l + 1) = β := by rw [hl, p.tm_out (Nat.lt_succ_self _), mul_one]
    rw [S.spend_pos (by omega) (by rw [h2]; exact hβ), h2, h1, hinv p.l le_rfl, log_det_smul hc (hpd p.l le_rfl),
      log_det_smul (inv_pos.mpr hβ) PosDef.one, det_one, Real.log_one, Real.log_inv]
    have h3 : Real.log (1 + β ^ 2) = Real.log (β + β⁻¹) + Real.log β := by
      rw [← Real.log_mul hc.ne' hβ.ne']; congr 1; field_simp; ring
    rw [h3]; field_simp; ring
  have h : S.budget = ∑ j ∈ Finset.range (p.l + 2), S.spend j := rfl
  rw [h, Finset.sum_range_succ, Finset.sum_range_succ', e0, e2,
    Finset.sum_congr rfl fun j hj => e1 j (Finset.mem_range.mp hj), ← Finset.mul_sum, Scale.cost2]
  ring

/-- The budget is controlled by the frame cost. -/
theorem sched_budget_le : (p.sched hβ).budget ≤ β⁻¹ * (2 * p.A + r * Real.log (1 + β ^ 2)) := by
  obtain ⟨hs0, hs1⟩ := sc_mem hβ
  rw [p.sched_budget hβ, p.A_eq]
  exact mul_le_mul_of_nonneg_left (add_le_add (p.resolvent.scale hs0 hs1) le_rfl) (inv_nonneg.mpr hβ.le)
end Path
end Projection.Law
#print axioms Projection.Law.Path.sched_budget_le
