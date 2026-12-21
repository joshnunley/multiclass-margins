import Basis
/-! The low-overlap part of the exponent and the passage to a density.
A Gaussian integration bound is required separately. -/
noncomputable section
namespace Multi.Rare
open Matrix Real Finset

theorem bulk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : Matrix ι ι ℝ) (h : (1-R*Rᵀ).PosDef)
    {F : ℝ} (hermite : F ≤ (R*Rᵀ).trace/4) :
    F + log (1-R*Rᵀ).det/2 ≤ -(R*Rᵀ).trace/4 := by
  have he := logtrace h
  rw [trace_sub,trace_one] at he
  linarith

theorem average {ι : Type*} [Fintype ι] (prob f : ι → ℝ)
    (hp : ∀ i, 0 ≤ prob i) (hs : ∑ i, prob i=1) {b : ℝ}
    (each : ∀ i, f i+b ≤ -1) : (∑ i, prob i*f i)+b ≤ -1 := by
  have h := sum_le_sum (s:=univ) fun i _ =>
    mul_le_mul_of_nonneg_left (show f i ≤ -1-b by linarith [each i]) (hp i)
  rw [← sum_mul,hs] at h
  linarith

theorem weight {n : ℕ} {d F h m : ℝ}
    (hd : 0 < d) (hf : 0 ≤ F) (hm : 0 < m)
    (exponent : (n : ℝ)/d*(F-1)+log m/2 ≤ h) :
    F^n*m^(d/2) ≤ exp (d*h) := by
  have h1 : F ≤ exp (F-1) := by linarith [add_one_le_exp (F-1)]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hf h1 n)
    (Real.rpow_pos_of_pos hm _).le).trans ?_
  rw [← exp_nat_mul,rpow_def_of_pos hm,← exp_add,exp_le_exp]
  have he := mul_le_mul_of_nonneg_left exponent hd.le
  have eq : d*((n : ℝ)/d*(F-1)+log m/2) =
      n*(F-1)+log m*(d/2) := by field_simp
  linarith

end Multi.Rare
#print axioms Multi.Rare.bulk
#print axioms Multi.Rare.average
#print axioms Multi.Rare.weight
