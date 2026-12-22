import Bands.SecondMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The capacity of unrestricted search for a small margin, equation (3) of the paper. The first
and second moments give the same value up to a constant. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace Band

/-- The logarithm of the inverse margin. -/
def lev (a : ℝ) : ℝ := Real.log (1 / a)

/-- The leading term `log (1 / a) + log log (1 / a)`. -/
def lead (a : ℝ) : ℝ := lev a + Real.log (lev a)

lemma lev_tendsto : Tendsto lev (𝓝[>] 0) atTop := by
  have h : Tendsto (fun a : ℝ => 1 / a) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero (𝕜 := ℝ)
  exact Real.tendsto_log_atTop.comp h

/-- The logarithm is eventually below any positive multiple. -/
lemma log_small {ε : ℝ} (hε : 0 < ε) (K : ℝ) : ∀ᶠ L : ℝ in atTop, Real.log L + K ≤ ε * L := by
  have h := Real.isLittleO_log_id_atTop.def (half_pos hε)
  filter_upwards [h, eventually_ge_atTop (2 * K / ε), eventually_ge_atTop 1] with L h1 h2 h3
  rw [id, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ L)] at h1
  have h4 := (le_abs_self _).trans h1
  rw [div_le_iff₀ hε] at h2
  linarith

lemma lead_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in 𝓝[>] (0 : ℝ), lead a * √a ≤ ε := by
  have h1 : Tendsto (fun a : ℝ => Real.log a * a ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h2 := h1.eventually_const_lt (show -(ε / 2) < 0 by linarith)
  filter_upwards [h2, lev_tendsto.eventually (log_small one_pos 0), self_mem_nhdsWithin]
    with a h3 h4 h5
  have h6 : lev a = -Real.log a := by rw [lev, one_div, Real.log_inv]
  rw [Real.sqrt_eq_rpow]
  have h7 : lead a ≤ 2 * lev a := by rw [lead]; linarith
  have h8 := mul_le_mul_of_nonneg_right h7 (Real.rpow_nonneg (le_of_lt h5) (1 / 2 : ℝ))
  rw [h6] at h8
  linarith

/-- The constant in the bound for nearly parallel directions. -/
def edge : ℝ := 0.3 * far

lemma edge_pos : 0 < edge := by have := far_pos; unfold edge; positivity
lemma edge_lt_one : edge < 1 := by have := far_le_one; unfold edge; linarith

/-- The exponent is negative away from orthogonal directions. -/
lemma exponent : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ β ρ κ : ℝ, 0 ≤ β → β ≤ lead a + Real.log edge →
    0 ≤ ρ → 0 < κ → κ ^ 2 ≤ 3 / 4 → ρ ≤ 0.8 * (a / κ) → (κ ≤ a → ρ ≤ 1 - edge * (κ / a)) →
    β * ρ + Real.log κ ≤ -(1 / 20) := by
  have hlt : Real.log edge < 0 := Real.log_neg edge_pos edge_lt_one
  filter_upwards [lead_small (show (0 : ℝ) < 1 / 16 by norm_num),
    lev_tendsto.eventually (log_small (show (0 : ℝ) < 0.2 by norm_num) 4),
    lev_tendsto.eventually (eventually_ge_atTop (Real.exp (-Real.log edge))),
    lev_tendsto.eventually (eventually_ge_atTop 1), self_mem_nhdsWithin] with a h1 h2 h3 h4 h5
  intro β ρ κ hβ hβ' hρ hκ hκ2 hρ1 hρ2
  have ha : 0 < a := h5
  have hs : 0 < √a := Real.sqrt_pos.2 ha
  have hL : lev a = -Real.log a := by rw [lev, one_div, Real.log_inv]
  have hl0 : 0 ≤ Real.log (lev a) := Real.log_nonneg h4
  have hl : -Real.log edge ≤ Real.log (lev a) := by
    rw [← Real.log_exp (-Real.log edge)]
    exact Real.log_le_log (Real.exp_pos _) h3
  have hB : β ≤ lead a := by linarith
  have hlead : 0 ≤ lead a := hβ.trans hB
  set z := κ / a with hz
  have hz0 : 0 < z := by positivity
  have hκz : Real.log κ = Real.log z - lev a := by
    rw [hz, Real.log_div hκ.ne' ha.ne', hL]; ring
  have haz : a / κ = 1 / z := by rw [hz, one_div_div]
  rcases le_or_gt κ a with hc | hc
  · have h6 : z ≤ 1 := (div_le_one ha).2 hc
    have h7 := hρ2 hc
    have h8 : β * ρ ≤ (lead a + Real.log edge) * (1 - edge * z) :=
      mul_le_mul hβ' h7 hρ (hβ.trans hβ')
    have h9 := outer_max hz0 edge_pos (by linarith : 0 < lev a)
    have h10 : 0 ≤ edge * z * (Real.log (lev a) + Real.log edge) :=
      mul_nonneg (mul_nonneg edge_pos.le hz0.le) (by linarith)
    rw [hκz]
    rw [lead] at h8
    linarith
  · have hz1 : 1 < z := (one_lt_div ha).2 hc
    rcases le_or_gt (√a) κ with hc2 | hc2
    · have h6 : a / κ ≤ √a := by
        rw [div_le_iff₀ hκ]
        calc a = √a * √a := (Real.mul_self_sqrt ha.le).symm
          _ ≤ √a * κ := by gcongr
      have h7 : β * ρ ≤ lead a * (0.8 * √a) :=
        mul_le_mul hB (hρ1.trans (by linarith)) hρ hlead
      have h8 : Real.log κ ≤ -(1 / 8) := by
        have h9 : Real.log (κ ^ 2) ≤ κ ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_pow] at h9; push_cast at h9; linarith
      linarith
    · have h6 : Real.log κ ≤ -lev a / 2 := by
        have h7 := Real.log_le_log hκ hc2.le
        rw [Real.log_sqrt ha.le] at h7
        rw [hL]; linarith
      rw [haz] at hρ1
      rcases le_or_gt 4 z with hz4 | hz4
      · have h7 : 1 / z ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hz4
        have h8 : β * ρ ≤ lead a * 0.2 := mul_le_mul hB (by linarith) hρ hlead
        rw [lead] at h8
        linarith
      · have h7 : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz1.le
        have h8 : β * ρ ≤ lead a * 0.8 := mul_le_mul hB (by linarith) hρ hlead
        have h9 : Real.log z ≤ 3 := by
          have := Real.log_le_sub_one_of_pos hz0; linarith
        rw [lead] at h8
        rw [hκz]
        linarith

lemma exp_two {y : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1 / 2) : Real.exp y ≤ 1 + 2 * y := by
  have h1 := Real.add_one_le_exp (-y)
  have h2 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos y).le
  rw [h2] at h3
  by_contra! h
  nlinarith

lemma cosine_exp {t : ℝ} (ht : t ^ 2 ≤ 1 / 3) : cosine t ≤ Real.exp (-(3 / 8 * t ^ 2)) := by
  have hc := cosine_pos t
  have h1 := cosine_sq t
  have h2 := Real.add_one_le_exp (-(3 / 4 * t ^ 2))
  have h3 : cosine t ^ 2 ≤ Real.exp (-(3 / 8 * t ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have e : ((2 : ℕ) : ℝ) * -(3 / 8 * t ^ 2) = -(3 / 4 * t ^ 2) := by push_cast; ring
    rw [e]
    refine le_trans ?_ h2
    have h4 : 0 < 1 + t ^ 2 := by positivity
    have h5 : cosine t ^ 2 = 1 / (1 + t ^ 2) := by rw [eq_div_iff h4.ne']; exact h1
    rw [h5, div_le_iff₀ h4]
    nlinarith [sq_nonneg t]
  exact le_of_sq_le_sq h3 (Real.exp_pos _).le

section Point
variable {a : ℝ} {n m : ℕ}

lemma cosine_corr (t : ℝ) : √(1 - (t * cosine t) ^ 2) = cosine t := by
  have h1 : 1 - (t * cosine t) ^ 2 = cosine t ^ 2 := by linear_combination -(cosine_sq t)
  rw [h1, Real.sqrt_sq (cosine_pos t).le]

/-- The integrand near orthogonal directions. -/
lemma near {t : ℝ} (ha1 : a ≤ 1) (hp : band a ≤ 1 / 2) (hn : 128 * n * band a ^ 2 ≤ m + 1)
    (ht : t ^ 2 ≤ 1 / 3) :
    out a (t * cosine t) ^ n * cosine t ^ (m + 1) ≤
      ((1 - band a) ^ n) ^ 2 * Real.exp (-((m + 1) / 4) * t ^ 2) := by
  set p := band a with hpdef
  have hp0 : 0 ≤ p := band_nonneg a
  have hc := cosine_pos t
  have hq := cosine_sq t
  set q := t * cosine t with hqdef
  have hqs : q ^ 2 + cosine t ^ 2 = 1 := by rw [hqdef]; linear_combination hq
  have hc1 : cosine t ^ 2 ≤ 1 := by nlinarith [sq_nonneg q]
  have hqt : q ^ 2 ≤ t ^ 2 := by
    rw [hqdef, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg t) hc1
  have hq4 : q ^ 2 ≤ 1 / 4 := by
    have : q ^ 2 * (1 + t ^ 2) = t ^ 2 := by rw [hqdef]; linear_combination t ^ 2 * hq
    nlinarith [sq_nonneg q, sq_nonneg t]
  have h1 : out a q ≤ (1 - p) ^ 2 * Real.exp (16 * p ^ 2 * t ^ 2) := by
    have h2 := both_small ha1 hc hqs hq4
    have h3 := exp_two (y := 2 * q ^ 2) (by positivity) (by linarith)
    have h4 : both a q (cosine t) ≤ p ^ 2 * (1 + 4 * t ^ 2) :=
      h2.trans (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg p))
    have h5 : 1 / 4 ≤ (1 - p) ^ 2 := by nlinarith
    have h6 := Real.add_one_le_exp (16 * p ^ 2 * t ^ 2)
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (1 - p))
    have h8 : 0 ≤ p ^ 2 * t ^ 2 := by positivity
    rw [out, hqdef, cosine_corr, ← hqdef]
    nlinarith [mul_le_mul_of_nonneg_left h5 h8]
  have h0 : 0 ≤ out a q := by
    rw [out, hqdef, cosine_corr, ← hqdef]
    have : 0 ≤ both a q (cosine t) := measureReal_nonneg
    linarith
  calc out a q ^ n * cosine t ^ (m + 1)
      ≤ ((1 - p) ^ 2 * Real.exp (16 * p ^ 2 * t ^ 2)) ^ n *
          Real.exp (-(3 / 8 * t ^ 2)) ^ (m + 1) := by
        gcongr
        exact cosine_exp ht
    _ = ((1 - p) ^ n) ^ 2 * Real.exp (n * (16 * p ^ 2 * t ^ 2) + (m + 1 : ℕ) * -(3 / 8 * t ^ 2)) := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_add, ← pow_mul, ← pow_mul,
          mul_comm 2 n, mul_assoc]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg t)]

/-- The integrand away from orthogonal directions. -/
lemma away {t β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hp : band a ≤ 1 / 2) (hm : 2 < m)
    (hβ : n * band a = β * (1 - band a) ^ 2 * (m - 2)) (hβ' : β ≤ lead a + Real.log edge)
    (hexp : ∀ β ρ κ : ℝ, 0 ≤ β → β ≤ lead a + Real.log edge → 0 ≤ ρ → 0 < κ → κ ^ 2 ≤ 3 / 4 →
      ρ ≤ 0.8 * (a / κ) → (κ ≤ a → ρ ≤ 1 - edge * (κ / a)) → β * ρ + Real.log κ ≤ -(1 / 20))
    (ht : 1 / 3 ≤ t ^ 2) :
    out a (t * cosine t) ^ n * cosine t ^ (m + 1) ≤
      ((1 - band a) ^ n) ^ 2 * (Real.exp (-(1 / 20) * (m - 2)) * (1 + t ^ 2)⁻¹) := by
  set p := band a with hpdef
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) (band_ge ha.le ha1)
  have hm2 : (0 : ℝ) < m - 2 := by
    have : (2 : ℝ) < m := by exact_mod_cast hm
    linarith
  have hc := cosine_pos t
  have hq := cosine_sq t
  have hp1 : 0 < (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                   positivity
  set q := t * cosine t with hqdef
  have hqs : q ^ 2 + cosine t ^ 2 = 1 := by rw [hqdef]; linear_combination hq
  have hκ2 : cosine t ^ 2 ≤ 3 / 4 := by nlinarith [sq_nonneg (cosine t)]
  have hb0 : 0 ≤ both a q (cosine t) := measureReal_nonneg
  set ρ := both a q (cosine t) / p with hρ
  have hbρ : both a q (cosine t) = p * ρ := by rw [hρ]; field_simp
  have hβ0 : 0 ≤ β := by
    by_contra! h
    have h1 : β * (1 - p) ^ 2 * (m - 2) < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h hp1) hm2
    have h2 : 0 ≤ n * p := by positivity
    linarith
  have key := hexp β ρ (cosine t) hβ0 hβ' (by positivity) hc hκ2
    (by rw [hρ, div_le_iff₀' hp0]; exact both_moderate ha.le hc q)
    (fun h => by
      rw [hρ, div_le_iff₀' hp0, edge]; exact both_parallel ha1 hc h hqs)
  have h1 : out a q ≤ (1 - p) ^ 2 * Real.exp (p * ρ / (1 - p) ^ 2) := by
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (p * ρ / (1 - p) ^ 2)) hp1.le
    rw [mul_add, mul_div_cancel₀ _ hp1.ne'] at h2
    rw [out, hqdef, cosine_corr, ← hqdef, hbρ]
    nlinarith [sq_nonneg p]
  have h0 : 0 ≤ out a q := by
    rw [out, hqdef, cosine_corr, ← hqdef]; linarith
  have h2 : n * (p * ρ / (1 - p) ^ 2) = (m - 2) * (β * ρ) := by
    rw [← mul_div_assoc, div_eq_iff hp1.ne', ← mul_assoc, hβ]; ring
  have h3 : cosine t ^ (m + 1) = Real.exp ((m - 2) * Real.log (cosine t)) * cosine t ^ 3 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hm
    rw [show ((2 + k + 1 : ℕ) : ℝ) - 2 = (k + 1 : ℕ) by push_cast; ring, Real.exp_nat_mul,
      Real.exp_log hc, ← pow_add]
    congr 1; omega
  have h4 : cosine t ^ 3 ≤ (1 + t ^ 2)⁻¹ := by
    have h5 : cosine t ^ 2 = (1 + t ^ 2)⁻¹ := eq_inv_of_mul_eq_one_left hq
    have h6 : cosine t ≤ 1 := by nlinarith
    rw [← h5]; exact pow_le_pow_of_le_one hc.le h6 (by norm_num)
  calc out a q ^ n * cosine t ^ (m + 1)
      ≤ ((1 - p) ^ 2 * Real.exp (p * ρ / (1 - p) ^ 2)) ^ n * cosine t ^ (m + 1) := by gcongr
    _ = ((1 - p) ^ n) ^ 2 * (Real.exp ((m - 2) * (β * ρ + Real.log (cosine t))) * cosine t ^ 3) := by
        rw [mul_pow, ← Real.exp_nat_mul, h2, h3, mul_add, Real.exp_add, ← pow_mul, ← pow_mul,
          mul_comm 2 n]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (Real.exp_le_exp.2 ?_) h4 (by positivity)
          (Real.exp_pos _).le) (by positivity)
        have := mul_le_mul_of_nonneg_left key hm2.le
        linarith

/-- The second moment ratio is bounded by an absolute constant and a small error. -/
lemma ratio_bound {β : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hp : band a ≤ 1 / 2) (hm : 2 < m)
    (hn : 128 * n * band a ^ 2 ≤ m + 1)
    (hβ : n * band a = β * (1 - band a) ^ 2 * (m - 2)) (hβ' : β ≤ lead a + Real.log edge)
    (hexp : ∀ β ρ κ : ℝ, 0 ≤ β → β ≤ lead a + Real.log edge → 0 ≤ ρ → 0 < κ → κ ^ 2 ≤ 3 / 4 →
      ρ ≤ 0.8 * (a / κ) → (κ ≤ a → ρ ≤ 1 - edge * (κ / a)) → β * ρ + Real.log κ ≤ -(1 / 20)) :
    1 ≤ (sample n (m + 1)).real {X | Feasible a X} *
      (√(4 * Real.pi) + √m * (Real.exp (-(1 / 20) * (m - 2)) * Real.pi)) := by
  set B := ((1 - band a) ^ n) ^ 2
  have hB : 0 < B := by
    have : 0 < 1 - band a := by linarith
    positivity
  set c := Real.exp (-(1 / 20) * ((m : ℝ) - 2))
  have hc : 0 < c := Real.exp_pos _
  have hmr : (0 : ℝ) < m + 1 := by positivity
  have i1 : Integrable fun t : ℝ => Real.exp (-((m + 1) / 4 : ℝ) * t ^ 2) :=
    integrable_exp_neg_mul_sq (by positivity)
  have i2 : Integrable fun t : ℝ => c * (1 + t ^ 2)⁻¹ := integrable_inv_one_add_sq.const_mul c
  have i3 : Integrable fun t : ℝ => B * (√m * (Real.exp (-((m + 1) / 4 : ℝ) * t ^ 2) +
      c * (1 + t ^ 2)⁻¹)) := ((i1.add i2).const_mul _).const_mul _
  have h1 : ∫⁻ t, ENNReal.ofReal (out a (t * cosine t) ^ n) *
      ENNReal.ofReal (√m * cosine t ^ (m + 1)) ≤
      ENNReal.ofReal (B * (√(4 * Real.pi) + √m * (c * Real.pi))) := by
    have h2 : ∀ t : ℝ, ENNReal.ofReal (out a (t * cosine t) ^ n) *
        ENNReal.ofReal (√m * cosine t ^ (m + 1)) ≤ ENNReal.ofReal (B * (√m *
          (Real.exp (-((m + 1) / 4 : ℝ) * t ^ 2) + c * (1 + t ^ 2)⁻¹))) := by
      intro t
      have hcp := cosine_pos t
      have h0 : 0 ≤ out a (t * cosine t) := by
        have : 0 ≤ both a (t * cosine t) √(1 - (t * cosine t) ^ 2) := measureReal_nonneg
        rw [out]; linarith
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 := (Real.exp_pos (-((m + 1) / 4 : ℝ) * t ^ 2)).le
      have e2 : 0 ≤ c * (1 + t ^ 2)⁻¹ := by positivity
      have h3 : out a (t * cosine t) ^ n * cosine t ^ (m + 1) ≤
          B * (Real.exp (-((m + 1) / 4 : ℝ) * t ^ 2) + c * (1 + t ^ 2)⁻¹) := by
        rcases le_total (t ^ 2) (1 / 3) with ht | ht
        · exact (near ha1 hp hn ht).trans (mul_le_mul_of_nonneg_left (by linarith) hB.le)
        · exact (away ha ha1 hp hm hβ hβ' hexp ht).trans
            (mul_le_mul_of_nonneg_left (by linarith) hB.le)
      have h4 := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg (m : ℝ))
      linarith
    refine (lintegral_mono h2).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i3 (Eventually.of_forall fun t => by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_const_mul, integral_add i1 i2, integral_const_mul,
      integral_univ_inv_one_add_sq, integral_gaussian]
    refine mul_le_mul_of_nonneg_left ?_ hB.le
    rw [mul_add]
    refine add_le_add_left ?_ _
    rw [← Real.sqrt_mul (Nat.cast_nonneg m)]
    refine Real.sqrt_le_sqrt ?_
    rw [div_div_eq_mul_div, ← mul_div_assoc, div_le_iff₀ hmr]
    nlinarith [Real.pi_pos]
  have h2 := (second_moment_bound (n := n) (a := a) (by omega : 0 < m)).trans
    (mul_le_mul' le_rfl h1)
  rw [← ENNReal.ofReal_pow (by have := band_le_one a; have : 0 ≤ 1 - band a := by linarith
                               positivity), ← ofReal_measureReal,
    ← ENNReal.ofReal_mul measureReal_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : B * 1 ≤ B * ((sample n (m + 1)).real {X | Feasible a X} *
      (√(4 * Real.pi) + √m * (c * Real.pi))) := by
    rw [mul_one]; refine h2.trans (le_of_eq ?_); ring
  exact le_of_mul_le_mul_left h3 hB

end Point

end Band
