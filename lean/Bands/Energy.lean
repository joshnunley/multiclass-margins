import Bands.Moments

/-! Every law in the region can be fitted in every row. Small sets of rows carry little energy by
uniform integrability, so the correction applies to the fit of `Access.products_attained`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section rows
variable {n r : ℕ}

lemma lintegral_rowLaw (hn : 0 < n) (M : Mat n r) {F : (Fin r → ℝ) → ℝ} (hF : Measurable F)
    (h0 : ∀ x, 0 ≤ F x) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂(rowLaw M) = ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i, F (M i)) := by
  have := unif_prob hn
  rw [rowLaw, lintegral_map hF.ennreal_ofReal (measurable_of_countable _)]
  have h1 := ofReal_integral_eq_lintegral_ofReal (μ := unif n) (f := fun i => F (M i)) .of_finite
    (Eventually.of_forall fun i => h0 _)
  rw [integral_unif] at h1
  exact h1.symm

/-- **Energy of small sets of rows.** -/
lemma energy_small {ν : Measure (Fin r → ℝ)} (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞)
    {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ η > 0, ∃ ε > 0, ∀ n : ℕ, 0 < n → ∀ M Y : Mat n r,
      W2 (rowLaw M) ν < ENNReal.ofReal ε → ‖M - Y‖ ≤ ε * √n →
      ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ∑ j, Y i j ^ 2 ≤ c₀ ^ 2 * n := by
  obtain ⟨R, hR, h1⟩ := exists_radius hν (show 0 < c₀ ^ 2 / 32 by positivity)
  refine ⟨c₀ ^ 2 / (16 * (R ^ 2 + 1)), by positivity, c₀ / 7, by positivity,
    fun n hn M Y hM hY I hI => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := transfer (measurable_beyond R) (beyond_nonneg R) (beyond_le R)
    (show 0 < c₀ / 7 by positivity) hM
  rw [lintegral_rowLaw hn M (measurable_beyond R) (beyond_nonneg R)] at h2
  have h3 : (n : ℝ)⁻¹ * ∑ i, beyond R (M i) ≤ 2 * (c₀ ^ 2 / 32) + 2 * (c₀ / 7) ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (q := c₀ ^ 2 / 32) (by norm_num)]
    refine add_le_add ?_ le_rfl
    rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h1 2
  rw [inv_mul_le_iff₀ hn'] at h3
  have h4 : ∑ i ∈ I, beyond R (M i) ≤ ∑ i, beyond R (M i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => beyond_nonneg _ _
  have h5 : ∑ i ∈ I, ∑ j, M i j ^ 2 ≤ I.card * (2 * R ^ 2) + 2 * ∑ i ∈ I, beyond R (M i) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have := dot_le_beyond R (M i)
    simpa [dotProduct, sq] using this
  have h6 : ∑ i ∈ I, ∑ j, (M - Y) i j ^ 2 ≤ (c₀ / 7) ^ 2 * n := by
    calc ∑ i ∈ I, ∑ j, (M - Y) i j ^ 2 ≤ ∑ i, ∑ j, (M - Y) i j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
            Finset.sum_nonneg fun j _ => sq_nonneg _
      _ = ‖M - Y‖ ^ 2 := (norm_sq _).symm
      _ ≤ (c₀ / 7 * √n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hY 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hn'.le]
  have h7 : ∑ i ∈ I, ∑ j, Y i j ^ 2 ≤
      2 * ∑ i ∈ I, ∑ j, M i j ^ 2 + 2 * ∑ i ∈ I, ∑ j, (M - Y) i j ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Matrix.sub_apply]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      nlinarith [sq_nonneg (2 * M i j - Y i j)]
  have h8 : (I.card : ℝ) * (2 * R ^ 2) ≤ c₀ ^ 2 / 8 * n := by
    calc (I.card : ℝ) * (2 * R ^ 2) ≤ c₀ ^ 2 / (16 * (R ^ 2 + 1)) * n * (2 * (R ^ 2 + 1)) := by
          gcongr; linarith
      _ = _ := by field_simp; ring
  set z := c₀ ^ 2 * (n : ℝ) with hz
  have hz0 : 0 ≤ z := by positivity
  have e3 : (n : ℝ) * (2 * (c₀ ^ 2 / 32) + 2 * (c₀ / 7) ^ 2) = (1 / 16 + 2 / 49) * z := by
    rw [hz]; ring
  have e6 : (c₀ / 7) ^ 2 * n = 1 / 49 * z := by rw [hz]; ring
  have e8 : c₀ ^ 2 / 8 * n = 1 / 8 * z := by rw [hz]; ring
  rw [e3] at h3
  rw [e6] at h6
  rw [e8] at h8
  clear_value z
  clear hI hY hM h2
  linarith

end rows

/-- A bound that holds for all sizes with the right ratio gives probability tending to zero. -/
lemma vanish_of_exp {u κ : ℝ} (hu : 0 < u) (hκ : 0 < κ) {n d : ℕ → ℕ} (h : Growing n d u)
    {B : ∀ n d : ℕ, Set (Mat n d)}
    (hB : ∀ n d : ℕ, 0 < n → u ^ 2 / 2 * n ≤ d → d ≤ 2 * u ^ 2 * n →
      gmat (Fin n) (Fin d) (B n d) ≤ ENNReal.ofReal (2 * Real.exp (-(κ * n)))) :
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (B (n k) (d k))) atTop (𝓝 0) := by
  have hratio : Tendsto (fun k => (d k / n k : ℝ)) atTop (𝓝 (u ^ 2)) := by
    refine (h.ratio.pow 2).congr fun k => Real.sq_sqrt (by positivity)
  have hdim : ∀ᶠ k in atTop, u ^ 2 / 2 * n k ≤ d k ∧ (d k : ℝ) ≤ 2 * u ^ 2 * n k := by
    have hu2 : 0 < u ^ 2 := by positivity
    filter_upwards [hratio.eventually (le_mem_nhds (show u ^ 2 / 2 < u ^ 2 by linarith)),
      hratio.eventually (ge_mem_nhds (show u ^ 2 < 2 * u ^ 2 by linarith))] with k h1 h2
    have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
    exact ⟨(le_div_iff₀ hn).1 h1, (div_le_iff₀ hn).1 h2⟩
  have hnlarge : Tendsto (fun k => (n k : ℝ)) atTop atTop := by
    have hdl : Tendsto (fun k => (d k : ℝ) / (2 * u ^ 2)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp h.large).atTop_div_const (by positivity)
    refine tendsto_atTop_mono' _ ?_ hdl
    filter_upwards [hdim] with k hk
    rw [div_le_iff₀ (by positivity)]; linarith [hk.2]
  have hsmall : Tendsto (fun k => ENNReal.ofReal (2 * Real.exp (-(κ * n k)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => 2 * Real.exp (-(κ * n k))) atTop (𝓝 (2 * 0)) :=
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (hnlarge.const_mul_atTop hκ))).const_mul 2
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsmall
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hdim] with k hk
  exact hB (n k) (d k) (h.pos k) hk.1 hk.2

/-- **Fitting every row.** Let `T` choose targets that are close in mean square to any array with
row law near `ν`. If `ν` is in the region, procedures with `O(log n)` products of width `r` return
rows within `2 a` of their targets, with probability tending to one. -/
theorem rows_attained {r : ℕ} {u : ℝ} (hu : 0 < u) {n d : ℕ → ℕ} (h : Growing n d u)
    (hr : ∀ k, r ≤ d k) {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u)
    {T : ∀ k, Mat (n k) r → Mat (n k) r} (hT : ∀ k, Measurable (T k))
    (hclose : ∀ δ > 0, ∃ ε > 0, ∀ᶠ k in atTop, ∀ M : Mat (n k) r,
      W2 (rowLaw M) ν < ENNReal.ofReal ε → ‖M - T k M‖ ≤ δ * √(n k))
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure Unit (n k) (d k) r r), 0 < K ∧
      (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∃ M : Mat (n k) r,
        W2 (rowLaw M) ν < ENNReal.ofReal ε ∧
        ∀ i, ‖row (X * (P k).output (m k) () X - T k M) i‖ ≤ 2 * a}) atTop (𝓝 0) := by
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hcor⟩ := row_correction hu
  obtain ⟨η, hη, ε₀, hε₀, hen⟩ := energy_small (region_moment hν) hc₀
  obtain ⟨δ, γ, K, hδ, hγ, hK, hprob⟩ := hcor a η ha hη
  obtain ⟨ε₁, hε₁, hcl⟩ := hclose (min δ ε₀) (lt_min hδ hε₀)
  set ε₂ := min ε (min ε₀ ε₁) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε (lt_min hε₀ hε₁)
  obtain ⟨m, P, hP⟩ := products_attained h hr hν hε₂0
  set s : ℕ → ℕ := fun k => ⌈K * (Real.log (n k) + 1)⌉₊ with hs
  have hlog : ∀ k, 0 ≤ Real.log (n k) := fun k => Real.log_natCast_nonneg _
  refine ⟨m + K + 1, fun k => m + s k,
    fun k => follow (P k) m (hT k) (a / √(n k)) γ (s k), by positivity, fun k => ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ K * (Real.log (n k) + 1) by
      have := hlog k; positivity)
    push_cast
    have h2 : (m : ℝ) ≤ m * (Real.log (n k) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hlog k])
    calc (m : ℝ) + s k ≤ m * (Real.log (n k) + 1) + K * (Real.log (n k) + 1) +
          (Real.log (n k) + 1) := by linarith [hlog k, h1.le]
      _ = _ := by ring
  · -- the correction works on most matrices
    have hbad : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}) atTop (𝓝 0) :=
      vanish_of_exp hu hκ h (B := fun n d => {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}) hprob
    have hsum := hP.add hbad
    rw [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hcl] with k hk
    refine (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le, not_not] at hno
    obtain ⟨h1, h2⟩ := hno
    refine hX ⟨X * (P k).output m () X, h1.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)),
      ?_⟩
    have h3 : W2 (rowLaw (X * (P k).output m () X)) ν < ENNReal.ofReal ε₁ :=
      h1.trans_le (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_right _ _)))
    have h4 : W2 (rowLaw (X * (P k).output m () X)) ν < ENNReal.ofReal ε₀ :=
      h1.trans_le (ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans (min_le_left _ _)))
    have h5 := hk _ h3
    have hq : (0 : ℝ) ≤ √(n k) := Real.sqrt_nonneg _
    have h6 := h2 r (T k (X * (P k).output m () X)) ((P k).output m () X) ((P k).orth _)
      (hen (n k) (h.pos k) _ _ h4 (h5.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hq)))
      (h5.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hq)) (s k) (Nat.le_ceil _)
    rw [follow_output]
    exact h6.2.1

end Band
