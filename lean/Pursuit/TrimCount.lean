import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
/-! The number of small deletion sets is subexponential. -/
open Finset
noncomputable section
namespace Projection.Law

/-- Sets whose complement has at most `ε n` elements. -/
def keeps (n : ℕ) (ε : ℝ) : Finset (Finset (Fin n)) := univ.filter fun S => (Sᶜ.card : ℝ) ≤ ε * n

theorem keeps_card (n : ℕ) (ε : ℝ) {s : ℝ} (hs : 0 < s) :
    ((keeps n ε).card : ℝ) ≤ Real.exp (n * (s * ε + Real.exp (-s))) := by
  have h : ∑ S : Finset (Fin n), Real.exp (s * (ε * n)) * Real.exp (-s) ^ (n - S.card) =
      Real.exp (s * (ε * n)) * (1 + Real.exp (-s)) ^ n := by
    rw [← mul_sum]
    congr 1
    simpa using Fin.sum_pow_mul_eq_add_pow (n := n) (1 : ℝ) (Real.exp (-s))
  calc ((keeps n ε).card : ℝ) = ∑ S ∈ keeps n ε, (1 : ℝ) := by simp
    _ ≤ ∑ S ∈ keeps n ε, Real.exp (s * (ε * n)) * Real.exp (-s) ^ (n - S.card) := by
        refine sum_le_sum fun S hS => ?_
        have hc : (Sᶜ.card : ℝ) ≤ ε * n := (mem_filter.mp hS).2
        have e : n - S.card = Sᶜ.card := by rw [card_compl, Fintype.card_fin]
        rw [e, ← Real.exp_nat_mul, ← Real.exp_add]
        apply Real.one_le_exp
        nlinarith
    _ ≤ ∑ S : Finset (Fin n), Real.exp (s * (ε * n)) * Real.exp (-s) ^ (n - S.card) :=
        sum_le_univ_sum_of_nonneg fun S => by positivity
    _ = Real.exp (s * (ε * n)) * (1 + Real.exp (-s)) ^ n := h
    _ ≤ Real.exp (s * (ε * n)) * Real.exp (Real.exp (-s)) ^ n := by
        gcongr
        linarith [Real.add_one_le_exp (Real.exp (-s))]
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

theorem exists_rate {η : ℝ} (hη : 0 < η) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, ε ≤ ε₀ → ∀ n : ℕ,
    ((keeps n ε).card : ℝ) ≤ Real.exp (η * n) := by
  obtain ⟨s, hs, hh⟩ : ∃ s : ℝ, 0 < s ∧ Real.exp (-s) ≤ η / 2 := by
    refine ⟨max 1 (-Real.log (η / 2)), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
    rw [← Real.exp_log (half_pos hη)]
    apply Real.exp_le_exp.mpr
    rw [Real.exp_log (half_pos hη)]
    linarith [le_max_right 1 (-Real.log (η / 2))]
  refine ⟨η / (2 * s), by positivity, fun ε hε n => (keeps_card n ε hs).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have : s * ε ≤ η / 2 := by
    calc s * ε ≤ s * (η / (2 * s)) := mul_le_mul_of_nonneg_left hε hs.le
      _ = η / 2 := by field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Projection.Law
#print axioms Projection.Law.keeps_card
#print axioms Projection.Law.exists_rate
