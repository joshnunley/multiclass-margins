import Trial
/-! Upper bound on the load. The shift representation and the Gaussian
estimates on missing and double-counted mass are analytic inputs. -/
noncomputable section
namespace Multi.Rare
open Real
theorem missing {r p m h soft bill B L : ℝ}
    (hs : 0 < soft)
    (union : r*(p-m)-h ≤ 1-soft)
    (tails : r*m+h ≤ r*p*(B/L))
    (drift : -2*log soft ≤ bill) :
    2*r*p*(1-B/L) ≤ bill := by
  linarith [log_le_sub_one_of_pos hs]

theorem price_volume {a L : ℝ} (ha : 0 < a) (hl : 0 < L) (eq : L=log a)
    (large : 1 ≤ a*L) :
    log (1+(a*L)^2) ≤ 2*(L+log L+1) := by
  have le : 1+(a*L)^2 ≤ 2*(a*L)^2 := by nlinarith
  have h := log_le_log (by positivity) le
  rw [log_mul (by norm_num) (by positivity),log_pow,log_mul ha.ne' hl.ne',← eq] at h
  norm_num at h
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem upper_load {a r p m h soft bill B L d : ℝ}
    (ha : 0 < a) (hl : 0 < L) (eq : L=log a) (large : 1 ≤ a*L)
    (hr : 0 < r) (hd : 0 < d) (hb : 0 ≤ B)
    (hL : 2*B ≤ L)
    (hs : 0 < soft)
    (union : r*(p-m)-h ≤ 1-soft)
    (tails : r*m+h ≤ r*p*(B/L))
    (drift : -2*log soft ≤ bill)
    (test : bill ≤ d*r*log (1+(a*L)^2)) :
    p/d ≤ L+log L+1+4*B := by
  have h1 := missing hs union tails drift
  have h2 := mul_le_mul_of_nonneg_left (price_volume ha hl eq large) (mul_pos hd hr).le
  have h3 : p/d*(1-B/L) ≤ L+log L+1 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*d*r by positivity)
    rw [show 2*d*r*(p/d*(1-B/L)) = 2*r*p*(1-B/L) by field_simp]
    linarith
  have h4 : B/L ≤ 1/2 := (div_le_iff₀ hl).mpr (by linarith)
  apply le_of_mul_le_mul_right _ (show 0 < 1-B/L by linarith)
  apply h3.trans
  have aux : (L+log L+1)*(B/L) ≤ 2*B := by
    have h := mul_le_mul_of_nonneg_right
      (show L+log L+1 ≤ 2*L by linarith [log_le_sub_one_of_pos hl]) (div_nonneg hb hl.le)
    rw [show 2*L*(B/L)=2*B by field_simp] at h
    exact h
  linarith [mul_le_mul_of_nonneg_left h4 hb]

end Multi.Rare
#print axioms Multi.Rare.missing
#print axioms Multi.Rare.price_volume
#print axioms Multi.Rare.upper_load
