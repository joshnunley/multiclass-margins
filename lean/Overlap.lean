import Trial
/-! Finite conditions in the scalar large-overlap estimate.
The bivariate Gaussian bounds on H/p and eventual inequalities for
the external parameters are inputs. -/
noncomputable section
namespace Multi.Rare
open Real

theorem small_z {L z c C κ A h : ℝ}
    (hL : 0 < L) (hz : 0 < z) (hk : 0 < κ)
    (load : A=L+log L-C) (half : L/2 ≤ A)
    (large : c ≤ C+1+log (κ/2)) (loss : h ≤ 1-κ*z) :
    A*h + (log z-L) ≤ -c := by
  have m := log_le_sub_one_of_pos (mul_pos (mul_pos (half_pos hk) hL) hz)
  rw [log_mul (mul_pos (half_pos hk) hL).ne' hz.ne',
      log_mul (half_pos hk).ne' hL.ne'] at m
  linarith [mul_le_mul_of_nonneg_left loss ((half_pos hL).le.trans half),
    mul_le_mul_of_nonneg_right half (mul_pos hk hz).le]

/-- Parameters after fixing the overlap cutoff and taking a large
enough Gaussian threshold. -/
structure Cutoff (L A c κ C B a : ℝ) : Prop where
  logpos : 0 < L
  kpos : 0 < κ
  load : A=L+log L-C
  half : L/2 ≤ A
  twice : A ≤ 2*L
  large : c ≤ C+1+log (κ/2)
  bounded : log L-C+log B+c ≤ κ*(L/2)
  decay : exp (-(B^2)/8) ≤ 1/8
  broad : c ≤ L/4
  far : 2*L*exp (-a/8) ≤ 1
  threshold : L=log a
  positive : 0 < a
  Bpos : 0 < B

theorem Cutoff.all_z {L A c κ C B a : ℝ} (p : Cutoff L A c κ C B a)
    {z h : ℝ} (hz : 0 < z) (loss : h ≤ 1-κ*min z 1)
    (density : h ≤ exp (-(z^2)/8)) (endpt : log z-L ≤ -c-1) :
    A*h + (log z-L) ≤ -c := by
  have ha := (half_pos p.logpos).le.trans p.half
  rcases le_total z 1 with lo|hi
  · rw [min_eq_left lo] at loss
    exact small_z p.logpos hz p.kpos p.load p.half p.large loss
  rw [min_eq_right hi,mul_one] at loss
  rcases le_total z B with mid|big
  · linarith [log_le_log hz mid,mul_le_mul_of_nonneg_left loss ha,
      mul_le_mul_of_nonneg_right p.half p.kpos.le,p.bounded,p.load]
  rcases le_total (z^2) a with inner|outer
  · have hzL := log_le_log (pow_pos hz 2) inner
    rw [log_pow,← p.threshold] at hzL
    norm_num at hzL
    have low := pow_le_pow_left₀ p.Bpos.le big 2
    have he := density.trans ((exp_le_exp.mpr (show -(z^2)/8 ≤ -(B^2)/8 by
      linarith)).trans p.decay)
    linarith [mul_le_mul_of_nonneg_left he ha,p.twice,p.broad]
  · have he := density.trans (exp_le_exp.mpr (show -(z^2)/8 ≤ -a/8 by linarith))
    linarith [mul_le_mul_of_nonneg_left he ha,
      mul_le_mul_of_nonneg_right p.twice (exp_pos (-a/8)).le,p.far]

theorem Cutoff.overlap {L A c κ C B a : ℝ} (p : Cutoff L A c κ C B a)
    {s h α : ℝ} (hα : α ≤ A) (hn : 0 ≤ h) (hs : s^2 < 1)
    (loss : h ≤ 1-κ*min (a*√(1-s^2)) 1) (sum : h ≤ exp (-(a^2)*(1-s)/4))
    (endpt : log (1-s^2)/2 ≤ -c-1) :
    α*h + log (1-s^2)/2 ≤ -c := by
  have ht := sub_pos.mpr hs
  have hz := mul_pos p.positive (sqrt_pos_of_pos ht)
  have he : log (a*√(1-s^2))-L=log (1-s^2)/2 := by
    rw [log_mul p.positive.ne' (sqrt_pos_of_pos ht).ne', log_sqrt ht.le,p.threshold]
    ring
  have hd : h ≤ exp (-((a*√(1-s^2))^2)/8) := by
    apply sum.trans
    rw [exp_le_exp,mul_pow,sq_sqrt ht.le]
    linarith [mul_nonneg (sq_nonneg a) (sq_nonneg (1-s))]
  linarith [p.all_z hz loss hd (he.le.trans endpt),mul_le_mul_of_nonneg_right hα hn]

end Multi.Rare
#print axioms Multi.Rare.small_z
#print axioms Multi.Rare.Cutoff.all_z
#print axioms Multi.Rare.Cutoff.overlap
