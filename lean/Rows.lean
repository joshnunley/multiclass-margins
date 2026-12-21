import Iteration
import Mathlib.Analysis.SpecialFunctions.Log.Basic
namespace Multi
noncomputable section
open Real
variable {n d r k : ℕ}
abbrev Scores (n k : ℕ) := Fin n → Fin k → ℝ

def Fits (label : Fin n → Fin k) (t : ℝ) (Y : Scores n k) :=
  ∀ i j, j ≠ label i → t ≤ Y i (label i)-Y i j

theorem difference {x y u v a : ℝ} (ha : 0 ≤ a) (h : (x-u)^2+(y-v)^2 ≤ (2*a)^2) :
    (u-v)-(x-y) ≤ 2*√2*a := by
  have hh : 0 ≤ 2*√2*a := by positivity
  apply le_of_sq_le_sq _ hh
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith [sq_nonneg ((x-u)+(y-v))]

theorem transfer {label : Fin n → Fin k} {Y X : Scores n k} {t t' a : ℝ}
    (h : Fits label t' Y) (ha : 0 ≤ a) (slack : 2*√2*a ≤ t'-t)
    (control : ∀ i j, j ≠ label i →
      (X i (label i)-Y i (label i))^2 + (X i j-Y i j)^2 ≤ (2*a)^2) : Fits label t X := by
  intro i j hj
  linarith [difference ha (control i j hj),h i j hj]

namespace Patch.Run
variable {p : Run d r}

theorem Estimates.everyRow (g : p.Estimates) {t t' a : ℝ} {label : Fin n → Fin k}
    {Y : Scores n k} (score : Mat d r → Scores n k)
    (target : Fits label t' Y) (ha : 0 ≤ a) (slack : 2*√2*a ≤ t'-t)
    (j : ℕ) (length : √(n : ℝ)*(p.q^j*p.E 0) ≤ a)
    (localError : ∀ i l, l ≠ label i →
      (score (p.Q j) i (label i)-Y i (label i))^2+(score (p.Q j) i l-Y i l)^2 ≤
      (a + √(n : ℝ)*p.E j)^2) :
    Frame (p.Q j) ∧ Fits label t (score (p.Q j)) := by
  obtain ⟨frame,_,decay,_⟩ := g.iterate j
  have h := (mul_le_mul_of_nonneg_left decay (sqrt_nonneg (n : ℝ))).trans length
  have he := g.nn j
  refine ⟨frame,transfer target ha slack ?_⟩
  intro i l hl
  exact (localError i l hl).trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

end Patch.Run

theorem logarithmic {N a q e : ℝ} (j : ℕ) (hN : 0 < N) (ha : 0 < a)
    (hq : 0 < q) (he : 0 < e)
    (long : log N/2+log e-log a ≤ j*(-log q)) :
    √N*(q^j*e) ≤ a := by
  rw [← log_le_log_iff (by positivity) ha, log_mul (by positivity) (by positivity),
      log_mul (by positivity) he.ne', log_sqrt hN.le,log_pow]
  linarith

end
end Multi
#print axioms Multi.difference
#print axioms Multi.transfer
#print axioms Multi.Patch.Run.Estimates.everyRow
#print axioms Multi.logarithmic
