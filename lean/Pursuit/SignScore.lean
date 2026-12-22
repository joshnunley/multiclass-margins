import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! Derivative of an n-replica tilt by t times a sign. The derivative
can be bounded on one compact set, independently of the number of sites. -/
open MeasureTheory Set Filter Real
noncomputable section
namespace Projection.Clock.Sign

def part (m t : ℝ) := ((1+m) * exp t + (1-m) * exp (-t)) / 2
def slope (m t : ℝ) := ((1+m) * exp t - (1-m) * exp (-t)) / 2
def ratio (n : ℕ) (u m t : ℝ) := exp (t*u) / part m t ^ n
def change (n : ℕ) (u m t : ℝ) :=
  (exp (t*u) * u * part m t ^ n - exp (t*u) * (n * part m t ^ (n-1) * slope m t)) /
    (part m t ^ n)^2

theorem part_pos {m : ℝ} (h : |m| ≤ 1) (t : ℝ) : 0 < part m t := by
  obtain ⟨l,r⟩ := abs_le.mp h
  apply div_pos _ (by norm_num : (0:ℝ) < 2)
  rcases r.eq_or_lt with rfl|v
  · simp
    positivity
  exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (exp_pos _).le)
    (mul_pos (by linarith) (exp_pos _))

theorem part_deriv (m t : ℝ) : HasDerivAt (part m) (slope m t) t := by
  have p := (((hasDerivAt_exp t).const_mul (1+m)).add
    ((hasDerivAt_id' t).neg.exp.const_mul (1-m))).div_const 2
  unfold part slope
  simpa [sub_eq_add_neg] using p

theorem ratio_deriv (n : ℕ) (u : ℝ) {m : ℝ} (h : |m| ≤ 1) (t : ℝ) :
    HasDerivAt (ratio n u m) (change n u m t) t := by
  unfold ratio
  simpa [change] using (((hasDerivAt_id' t).mul_const u).exp.fun_div
    ((part_deriv m t).fun_pow n) (pow_ne_zero n (part_pos h t).ne'))

@[simp] theorem ratio_zero (n : ℕ) (u m : ℝ) : ratio n u m 0 = 1 := by
  have z : part m 0 = 1 := by simp [part]
  simp [ratio,z]

@[simp] theorem change_zero (n : ℕ) (u m : ℝ) : change n u m 0 = u - n*m := by
  have z : part m 0 = 1 := by simp [part]
  have v : slope m 0 = m := by simp [slope]
  simp [change,z,v]

theorem bias (s : ℝ) : HasDerivAt (fun t => tanh (t*s)) s 0 := by
  have p := ((hasDerivAt_id' (0:ℝ)).mul_const s)
  have d := (p.exp.sub p.neg.exp).fun_div (p.exp.add p.neg.exp) (by simp)
  simp_rw [tanh_eq]
  simp only [Pi.neg_apply,Pi.add_apply,Pi.sub_apply,zero_mul,neg_zero,exp_zero,one_mul] at d
  convert d using 1 <;> first | rfl | ring

theorem bound (n : ℕ) : ∃ C : ℝ, ∀ (u m t : ℝ), |u| ≤ n → |m| ≤ 1 → |t| ≤ 1 →
    ‖change n u m t‖ ≤ C := by
  let K := Icc (-(n:ℝ)) n ×ˢ (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have h : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have c : ContinuousOn (fun z : ℝ × ℝ × ℝ => change n z.1 z.2.1 z.2.2) K := by
    unfold change
    refine ContinuousOn.div ?_ ?_ ?_
    · unfold part slope
      fun_prop
    · unfold part
      fun_prop
    intro z hz
    exact pow_ne_zero _ (pow_ne_zero _ (part_pos (abs_le.mpr hz.2.1) _).ne')
  obtain ⟨C,hC⟩ := h.exists_bound_of_continuousOn c
  exact ⟨C,fun u m t hu hm ht => hC (u,m,t) ⟨abs_le.mp hu,abs_le.mp hm,abs_le.mp ht⟩⟩

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.ratio_deriv
#print axioms Projection.Clock.Sign.change_zero
#print axioms Projection.Clock.Sign.bias
#print axioms Projection.Clock.Sign.bound
