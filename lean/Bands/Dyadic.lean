import Bands.Prices

/-! The dyadic price. We take the height-times-displacement bound for mass
loss as input. The estimate is uniform in the number of price drops. -/
namespace Band
open Finset

theorem geom_bound {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    (1 - r) * ∑ j ∈ range n, r ^ j ≤ 1 := by
  have h := geom_sum_mul r n
  nlinarith [pow_nonneg hr n]

theorem quarter_root {r : ℝ} (he : r^4 = 1/2) :
    r < 6/7 := by
  by_contra! hh
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6/7) hh 4
  linarith

theorem eighth_root {r : ℝ} (he : r^8 = 1/2) : r < 12/13 := by
  by_contra! hh
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 12/13) hh 8
  linarith

theorem geometric_seven {r : ℝ} (hr : 0 ≤ r) (he : r^4 = 1/2) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 7 := by
  have h := quarter_root he
  have s := geom_bound hr n
  have nn : 0 ≤ ∑ j ∈ range n, r ^ j := sum_nonneg fun _ _ => pow_nonneg hr _
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) nn]

theorem geometric_thirteen {r : ℝ} (hr : 0 ≤ r) (he : r^8 = 1/2) (n : ℕ) :
    ∑ j ∈ range n, r ^ j ≤ 13 := by
  have h := eighth_root he
  have s := geom_bound hr n
  have nn : 0 ≤ ∑ j ∈ range n, r ^ j := sum_nonneg fun _ _ => pow_nonneg hr _
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) nn]

theorem survives_drop {M N a : ℝ} (hm : 0 < M) (hu : M ≤ 2/3)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (loss : M - N ≤ M^2 * a / 3) :
    0 < N ∧ 1/N ≤ 1/M + 3/7 * a := by
  have h1 : 7/9*M ≤ N := by
    nlinarith [mul_le_mul_of_nonneg_left ha' (sq_nonneg M)]
  have hn : 0 < N := by linarith
  refine ⟨hn, ?_⟩
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hm.le ha)
  field_simp
  linarith

/-- Any finite prefix of the lower-bound price can be normalized at
a loss of at most a factor eight, including a truncated last interval. -/
theorem normalized_mass {r : ℝ} (hr : 0 ≤ r) (he : r^4 = 1/2)
    (M : ℕ → ℝ) (n : ℕ) (h0 : M 0 = 2/3)
    (mono : ∀ i < n, M (i+1) ≤ M i)
    (loss : ∀ i < n, M i - M (i+1) ≤ M i ^ 2 * r ^ i / 3)
    {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1 + ∑ i ∈ range (n+1), r ^ i) :
    1/36 ≤ M n / c := by
  have hq := quarter_root he
  have claim (j : ℕ) (hj : j ≤ n) :
      0 < M j ∧ M j ≤ 2/3 ∧
      1 / M j ≤ 3/2 + 3/7 * ∑ i ∈ range j, r ^ i := by
    induction j with
    | zero => rw [h0]; norm_num
    | succ j ih =>
      obtain ⟨hp,hu,hcst⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨hpn,hn⟩ := survives_drop hp hu (pow_nonneg hr j)
        (pow_le_one₀ hr (by linarith) (n := j)) (loss j hj)
      refine ⟨hpn, (mono j hj).trans hu, ?_⟩
      rw [sum_range_succ]
      linarith
  obtain ⟨hn,_,hrec⟩ := claim n le_rfl
  have hb : 1 / M n ≤ 9/2 := by linarith [geometric_seven hr he n]
  have hm := (div_le_iff₀ hn).mp hb
  apply (le_div_iff₀ hc).mpr
  linarith [geometric_seven hr he (n+1)]

end Band
