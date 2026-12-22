import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! A complex overlap with nonnegative real part at every tensor power
is nonnegative real. No trigonometric or density theorem is needed. -/
open Complex
namespace Projection.Clock

theorem real_powers {z : ℂ} (h : ∀ n : ℕ, 0 ≤ (z^n).re) :
    0 ≤ z.re ∧ z.im = 0 := by
  have hp : 0 ≤ z.re := by simpa using h 1
  refine ⟨hp,?_⟩
  by_contra hn
  have hz : z ≠ 0 := fun he => hn (he ▸ rfl)
  have pos (n : ℕ) : 0 < (z^n).re := by
    refine (h n).lt_of_ne fun he => ?_
    have ht := h (n+n)
    rw [pow_add,mul_re,← he] at ht
    have hi : (z^n).im = 0 := by nlinarith
    exact pow_ne_zero n hz (Complex.ext he.symm hi)
  have ha : 0 < z.re := by simpa using pos 1
  have aux (n : ℕ) :
      (n:ℝ)*z.im^2*(z^n).re ≤ z.re * ((z^n).im*z.im) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi : 0 ≤ (z^n).im*z.im := nonneg_of_mul_nonneg_right
        (le_trans (by exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (h n)) ih) ha
      rw [pow_succ z n,mul_re,mul_im,Nat.cast_succ]
      calc
        _ ≤ ((n:ℝ)+1)*z.im^2*((z^n).re*z.re) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ hi) (by positivity)
        _ = z.re * ((n:ℝ)*z.im^2*(z^n).re) + z.re * ((z^n).re*z.im^2) := by ring
        _ ≤ z.re * (z.re * ((z^n).im*z.im)) + z.re * ((z^n).re*z.im^2) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hp) le_rfl
        _ = _ := by ring
  obtain ⟨n,hn'⟩ := exists_nat_gt (z.re^2 / z.im^2)
  have he := mul_lt_mul_of_pos_right ((div_lt_iff₀ (sq_pos_of_ne_zero hn)).mp hn') (pos n)
  have ho := h (n+1)
  rw [pow_succ,mul_re] at ho
  have hw := mul_le_mul_of_nonneg_left (sub_nonneg.mp ho) hp
  nlinarith [aux n]

end Projection.Clock
#print axioms Projection.Clock.real_powers
