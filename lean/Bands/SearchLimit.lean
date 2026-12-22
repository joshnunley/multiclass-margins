import Bands.SearchCapacity

/-! Equation (3) of the paper in the proportional limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace Band

/-- The dimensions grow with ratio `n / d` tending to `α`. -/
structure Proportional {ι : Type*} (l : Filter ι) (n d : ι → ℕ) (α : ℝ) : Prop where
  large : Tendsto d l atTop
  ratio : Tendsto (fun i => (n i : ℝ) / d i) l (𝓝 α)

/-- The probability that some direction keeps all projections outside the band. -/
def success (a : ℝ) (n d : ℕ) : ℝ := (sample n d).real {X | Feasible a X}

lemma sqrt_exp_small : Tendsto (fun m : ℕ => √(m : ℝ) * (Real.exp (-(1 / 20) * ((m : ℝ) - 2)) *
    Real.pi)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have h2 : Tendsto (fun m : ℕ => (m : ℝ) / 20) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have h3 := ((h1.comp h2).const_mul (20 * Real.exp (1 / 10) * Real.pi))
  rw [mul_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun m => by positivity) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h4 : √(m : ℝ) ≤ m := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h5 : Real.exp (-(1 / 20) * ((m : ℝ) - 2)) =
      Real.exp (1 / 10) * Real.exp (-((m : ℝ) / 20)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5]
  simp only [Function.comp_apply, pow_one]
  calc √(m : ℝ) * (Real.exp (1 / 10) * Real.exp (-((m : ℝ) / 20)) * Real.pi)
      ≤ m * (Real.exp (1 / 10) * Real.exp (-((m : ℝ) / 20)) * Real.pi) := by gcongr
    _ = _ := by ring

/-- Below the threshold there is a solution with probability bounded below. -/
theorem search_lower : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
    band a * α ≤ Real.log (1 / a) + Real.log (Real.log (1 / a)) - C →
    ∀ {ι : Type} (l : Filter ι) (n d : ι → ℕ), Proportional l n d α →
      ∀ᶠ i in l, 1 / 4 ≤ success a (n i) (d i) := by
  refine ⟨1 - Real.log edge, ?_⟩
  filter_upwards [exponent, lead_small (show (0 : ℝ) < 1 / 256 by norm_num), self_mem_nhdsWithin,
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with a hexp h1 ha0 ha1
  intro α hα hle ι l n d hd
  have ha : 0 < a := ha0
  have ha2 : a < 1 / 2 := ha1.2
  have hle : band a * α ≤ lead a - (1 - Real.log edge) := hle
  set p := band a with hp
  have hlog : Real.log edge < 0 := Real.log_neg edge_pos edge_lt_one
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) (band_ge ha.le (by linarith))
  have hpa : p ≤ 0.8 * a := band_le ha.le
  have hp2 : p ≤ 1 / 2 := by linarith
  have hpα : 0 < p * α := by positivity
  have hlead : 0 < lead a := by linarith
  have hsa : a ≤ √a := by
    refine Real.le_sqrt_of_sq_le ?_; nlinarith
  have hla : lead a * a ≤ 1 / 256 := (mul_le_mul_of_nonneg_left hsa hlead.le).trans h1
  have hp1 : 0 < (1 - p) ^ 2 := by have : 0 < 1 - p := by linarith
                                   positivity
  -- limits of the scaled counts
  have hdr : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd.large
  have h2 : Tendsto (fun i => 1 - 3 / (d i : ℝ)) l (𝓝 1) := by
    have := (tendsto_const_nhds (x := (3 : ℝ))).div_atTop hdr
    simpa using this.const_sub 1
  have h3 : Tendsto (fun i => (n i : ℝ) / d i * p / ((1 - p) ^ 2 * (1 - 3 / (d i : ℝ)))) l
      (𝓝 (α * p / ((1 - p) ^ 2 * 1))) :=
    (hd.ratio.mul_const p).div (h2.const_mul _) (by rw [mul_one]; exact hp1.ne')
  have h4 : α * p / ((1 - p) ^ 2 * 1) < lead a + Real.log edge := by
    rw [mul_one, div_lt_iff₀ hp1]
    have h5 : 1 ≤ (1 + 8 * p) * (1 - p) ^ 2 := by nlinarith [mul_nonneg hp0.le hp0.le]
    have h6 : α * p * (1 + 8 * p) < lead a + Real.log edge := by
      have h7 : α * p * (8 * p) ≤ lead a * (8 * (0.8 * a)) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) hlead.le
      linarith
    calc α * p = α * p * 1 := (mul_one _).symm
      _ ≤ α * p * ((1 + 8 * p) * (1 - p) ^ 2) := by gcongr
      _ = α * p * (1 + 8 * p) * (1 - p) ^ 2 := by ring
      _ < _ := by gcongr
  have h5 : Tendsto (fun i => 128 * ((n i : ℝ) / d i) * p ^ 2) l (𝓝 (128 * α * p ^ 2)) :=
    (hd.ratio.const_mul 128).mul_const _
  have h6 : 128 * α * p ^ 2 < 1 := by
    have h7 : α * p * p ≤ lead a * (0.8 * a) :=
      mul_le_mul (by linarith) hpa hp0.le hlead.le
    linarith [show 128 * α * p ^ 2 = 128 * (α * p * p) by ring]
  have h7 : ∀ᶠ m : ℕ in atTop, √(4 * Real.pi) + √(m : ℝ) *
      (Real.exp (-(1 / 20) * ((m : ℝ) - 2)) * Real.pi) ≤ 4 := by
    have h8 : √(4 * Real.pi) < 3.9 := by
      rw [Real.sqrt_lt' (by norm_num)]
      have := Real.pi_lt_d2; norm_num; linarith
    filter_upwards [sqrt_exp_small.eventually_lt_const (show (0 : ℝ) < 0.1 by norm_num)] with m hm
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 h7
  filter_upwards [h3.eventually_lt_const h4, h5.eventually_lt_const h6,
    hd.large.eventually_ge_atTop (max (M + 1) 4)] with i k1 k2 k3
  have k4 : 4 ≤ d i := (le_max_right _ _).trans k3
  have k5 : M + 1 ≤ d i := (le_max_left _ _).trans k3
  obtain ⟨m, hm⟩ : ∃ m, d i = m + 1 := ⟨d i - 1, by omega⟩
  rw [hm] at k1 k2 k4 k5
  have hm2 : 2 < m := by omega
  have hmr : (2 : ℝ) < m := by exact_mod_cast hm2
  have hm1 : (0 : ℝ) < m + 1 := by linarith
  have k6 := hM m (by omega)
  push_cast at k1 k2
  have k7 := ratio_bound (n := n i) (m := m) ha (by linarith) hp2 hm2
    (by rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_one hm1] at k2; exact k2.le)
    (β := (n i : ℝ) / (m + 1) * p / ((1 - p) ^ 2 * (1 - 3 / ((m : ℝ) + 1)))) (by
      have e : 1 - 3 / ((m : ℝ) + 1) = (m - 2) / (m + 1) := by field_simp; ring
      have : (m : ℝ) - 2 ≠ 0 := by linarith
      have : (1 : ℝ) - p ≠ 0 := by linarith
      rw [e, ← hp]; field_simp) k1.le hexp
  rw [success, hm]
  have k8 := mul_le_mul_of_nonneg_left k6
    (measureReal_nonneg (μ := sample (n i) (m + 1)) (s := {X | Feasible a X}))
  linarith

/-- Above the threshold there is no solution with high probability. -/
theorem search_upper : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ α : ℝ,
    Real.log (1 / a) + Real.log (Real.log (1 / a)) + C ≤ band a * α →
    ∀ {ι : Type} (l : Filter ι) (n d : ι → ℕ), Proportional l n d α →
      Tendsto (fun i => success a (n i) (d i)) l (𝓝 0) := by
  refine ⟨5, ?_⟩
  filter_upwards [lev_tendsto.eventually (log_small one_pos 5),
    lev_tendsto.eventually (eventually_ge_atTop 1), self_mem_nhdsWithin,
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))] with a h1 h2 ha0 ha1
  intro α hle ι l n d hd
  have ha : 0 < a := ha0
  have ha2 : a < 1 / 2 := ha1.2
  have hle : lead a + 5 ≤ band a * α := hle
  set p := band a with hp
  have hpg : 0.48 * a ≤ p := band_ge ha.le (by linarith)
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hpg
  have hp1 : p ≤ 1 := band_le_one a
  have hl0 : 0 ≤ Real.log (lev a) := Real.log_nonneg h2
  have hM0 : 6 ≤ lead a + 5 := by rw [lead]; linarith
  have hM : 0 < p * α := by linarith
  have hα1 : 1 < α := by
    by_contra! h
    have : p * α ≤ 1 * 1 := by
      have : 0 < α := (mul_pos_iff_of_pos_left hp0).1 hM
      gcongr
    linarith
  have hα : 0 < α := by linarith
  -- the exponential rate
  set g : ℝ → ℝ := fun x => Real.log (2 * Real.exp 1 * x) - (x - 1) * p with hg
  have hgneg : g α < 0 := by
    have e1 : Real.log (2 * Real.exp 1 * α) = Real.log 2 + 1 + Real.log (p * α) - Real.log p := by
      rw [Real.log_mul (by positivity) hα.ne', Real.log_mul (by norm_num) (Real.exp_pos 1).ne',
        Real.log_exp, Real.log_mul hp0.ne' hα.ne']
      ring
    have e2 : -Real.log p ≤ lev a + 1 := by
      have h3 := Real.log_le_log (by positivity) hpg
      rw [Real.log_mul (by norm_num) ha.ne'] at h3
      have h4 : -1 ≤ Real.log 0.48 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact Real.exp_neg_one_lt_d9.le.trans (by norm_num)
      rw [lev, one_div, Real.log_inv]; linarith
    have e3 : Real.log (p * α) ≤ Real.log (lead a + 5) + (p * α - (lead a + 5)) := by
      have h3 : 0 < lead a + 5 := by linarith
      have h4 := Real.log_le_sub_one_of_pos (div_pos hM h3)
      rw [Real.log_div hM.ne' h3.ne'] at h4
      have h5 : p * α / (lead a + 5) - 1 ≤ p * α - (lead a + 5) := by
        rw [div_sub_one h3.ne', div_le_iff₀ h3]
        nlinarith
      linarith
    have e4 : Real.log (lead a + 5) ≤ Real.log (lev a) + 1 := by
      have h3 : lead a + 5 ≤ lev a * 2 := by rw [lead]; linarith
      have h4 := Real.log_le_log (by linarith) h3
      rw [Real.log_mul (by linarith) (by norm_num)] at h4
      linarith [Real.log_two_lt_d9]
    have e5 := Real.log_two_lt_d9
    simp only [hg]
    rw [e1]
    rw [lead] at e3 hle
    rw [lead] at e4
    linarith
  have hgc : Tendsto (fun i => g ((n i : ℝ) / d i)) l (𝓝 (g α)) := by
    refine Tendsto.comp (ContinuousAt.tendsto ?_) hd.ratio
    refine ContinuousAt.sub (ContinuousAt.log (by fun_prop) (by positivity)) (by fun_prop)
  have hdr : Tendsto (fun i => (d i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hd.large
  have h3 : Tendsto (fun i => Real.exp ((d i : ℝ) * g ((n i : ℝ) / d i))) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (hdr.atTop_mul_neg hgneg hgc)
  refine squeeze_zero' (Eventually.of_forall fun i => measureReal_nonneg) ?_ h3
  filter_upwards [hd.large.eventually_ge_atTop 1, hd.ratio.eventually_const_lt hα1] with i k1 k2
  have hdi : (0 : ℝ) < d i := by exact_mod_cast k1
  have hnd : (d i : ℝ) < n i := by rwa [lt_div_iff₀ hdi, one_mul] at k2
  have hnd' : d i ≤ n i := by exact_mod_cast hnd.le
  have k3 := first_moment (a := a) k1 hnd'
  rw [success, measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top k3).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (by positivity)]
  have k4 : 0 < 2 * Real.exp 1 * n i / d i := by
    have : (0 : ℝ) < n i := hdi.trans hnd
    positivity
  rw [← Real.exp_log k4, ← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hnd']
  congr 1
  simp only [hg]
  rw [mul_div_assoc]
  field_simp
  ring

/-- `c` is the capacity of unrestricted search at margin `a`. -/
def IsSearchCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, Proportional atTop n d α →
    (α < c → Tendsto (fun i => success a (n i) (d i)) atTop (𝓝 1)) ∧
    (c < α → Tendsto (fun i => success a (n i) (d i)) atTop (𝓝 0))

/-- There is a sequence with each ratio. -/
lemma exists_proportional {α : ℝ} (hα : 0 < α) : ∃ n d : ℕ → ℕ, Proportional atTop n d α := by
  refine ⟨fun k => ⌈α * k⌉₊, fun k => k, tendsto_id, ?_⟩
  exact (tendsto_nat_ceil_mul_div_atTop hα.le).comp tendsto_natCast_atTop_atTop

/-- **Equation (3).** The capacity of unrestricted search for a small margin. -/
theorem search_capacity : ∃ C : ℝ, ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ c : ℝ, 0 < c → IsSearchCapacity a c →
    |band a * c - (Real.log (1 / a) + Real.log (Real.log (1 / a)))| ≤ C := by
  obtain ⟨C₁, h1⟩ := search_lower
  obtain ⟨C₂, h2⟩ := search_upper
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [h1, h2, self_mem_nhdsWithin, (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))]
    with a k1 k2 ha0 ha1
  intro c hc hcap
  have hp : 0 < band a := lt_of_lt_of_le (by have : 0 < a := ha0
                                             positivity) (band_ge (le_of_lt ha0) ha1.2.le)
  rw [abs_le]
  set X := Real.log (1 / a) + Real.log (Real.log (1 / a))
  constructor
  · by_contra! h
    have h3 : c < (X - C₁) / band a := by
      rw [lt_div_iff₀ hp]; linarith [le_max_left C₁ C₂]
    obtain ⟨α, h4, h5⟩ := exists_between h3
    have hα : 0 < α := hc.trans h4
    obtain ⟨n, d, hd⟩ := exists_proportional hα
    have h6 := (hcap α hα n d hd).2 h4
    have h7 := k1 α hα (by rw [lt_div_iff₀ hp] at h5; linarith) atTop n d hd
    have h8 := ge_of_tendsto h6 h7
    norm_num at h8
  · by_contra! h
    have h3 : (X + C₂) / band a < c := by
      rw [div_lt_iff₀ hp]; linarith [le_max_right C₁ C₂]
    obtain ⟨α, h4, h5⟩ := exists_between (max_lt h3 hc)
    have hα : 0 < α := (le_max_right _ _).trans_lt h4
    obtain ⟨n, d, hd⟩ := exists_proportional hα
    have h6 := (hcap α hα n d hd).1 h5
    have h7 := k2 α (by
      have := (le_max_left _ _).trans_lt h4
      rw [div_lt_iff₀ hp] at this; linarith) atTop n d hd
    exact one_ne_zero (tendsto_nhds_unique h6 h7)

end Band
