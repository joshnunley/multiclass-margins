import Bands.Prices
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Sum

/-! The union bound and the near-parallel endpoint of the second moment. -/
noncomputable section
namespace Band
open Finset Real

def trials (n d : ℕ) : ℝ := ∑ j ∈ range (d+1), 2^j * (n.choose j : ℝ)

theorem count_trials {d n : ℕ} (hp : 0 < d) (hn : d ≤ n) :
    trials n d ≤ (2 * exp 1 * n / d)^d := by
  have dn : (d:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < (d:ℝ) := by exact_mod_cast hp
  have hnn : 0 < (n:ℝ) := hd.trans_le dn
  let t : ℝ := d / (2*(n:ℝ))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr (by linarith)
  apply le_of_mul_le_mul_left _ (pow_pos ht d)
  calc
    _ ≤ ∑ j ∈ range (d+1), (2*t)^j * (n.choose j : ℝ) := by
      rw [trials,mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [mul_pow]
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have h := pow_le_pow_of_le_one ht.le ht1 hjd
      calc
        _ ≤ t^j * (2^j * (n.choose j : ℝ)) :=
          mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    _ ≤ ∑ j ∈ range (n+1), (2*t)^j * (n.choose j : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hn))
      intro j _ _
      positivity
    _ = (2*t+1)^n := by simp [add_pow]
    _ ≤ (exp (2*t))^n := by gcongr; exact add_one_le_exp _
    _ = (exp 1)^d := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      unfold t
      congr 1
      field_simp
    _ = t^d * (2*exp 1*n/d)^d := by
      rw [← mul_pow]
      congr 1
      unfold t
      field_simp

/-- p is the failed mass per independent row. -/
theorem union_estimate {d n : ℕ} (hp : 0 < d) (hn : d ≤ n)
    {p : ℝ} (pu : p ≤ 1) :
    trials n d * (1-p)^(n-d) ≤ (2*exp 1*n/d)^d * exp (-((n-d:ℕ):ℝ)*p) := by
  have h := count_trials hp hn
  apply mul_le_mul h _ (by exact pow_nonneg (sub_nonneg.mpr pu) _) (by positivity)
  rw [neg_mul,← mul_neg,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (sub_nonneg.mpr pu)
    (by linarith [add_one_le_exp (-p)]) _

/-- Once s/a = z, maximizing log z − c L z leaves a constant after
adding log L. This cancels the second logarithm of the load. -/
theorem outer_max {z c L : ℝ} (hz : 0 < z) (hc : 0 < c) (hL : 0 < L) :
    log L + log z - c*L*z ≤ -1-log c := by
  have h := log_le_sub_one_of_pos (mul_pos (mul_pos hc hL) hz)
  rw [log_mul (mul_pos hc hL).ne' hz.ne',log_mul hc.ne' hL.ne'] at h
  linarith

theorem outer_bound {z c L K e : ℝ} (hz : 0 < z) (hc : 0 < c) (hL : 0 < L)
    (hk : e - log c ≤ K) :
    log L-K+e+log z-c*L*z ≤ -1 := by
  linarith [outer_max hz hc hL]

end Band
