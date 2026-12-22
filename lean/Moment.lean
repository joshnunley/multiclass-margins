import Reweight
/-! The second moment of the weights over pairs of uniform frames. It stays bounded when the number of rows per
dimension is a constant below the sum of the logarithm and the iterated logarithm, over the tail probability. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- Large overlaps form a partial matching of the scores. -/
theorem match_pairs {v : Fin r → Ev r} (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2) {U V : Matrix (Fin d) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) {q₀ a e : ℝ} (hq : 7 / 8 < q₀) (he : 0 ≤ e)
    (h : ∀ i j, ⟪app U (v i), app V (v j)⟫ < q₀ → meet a (app U (v i)) (app V (v j)) ≤ e) :
    ∃ (I : Finset (Fin r)) (τ : Fin r → Fin r), (∀ i ∈ I, q₀ ≤ ⟪app U (v i), app V (v (τ i))⟫) ∧
      ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) ≤ r ^ 2 * e + ∑ i ∈ I, meet a (app U (v i)) (app V (v (τ i))) := by
  classical
  let I : Finset (Fin r) := Finset.univ.filter fun i => ∃ j, q₀ ≤ ⟪app U (v i), app V (v j)⟫
  let τ (i : Fin r) : Fin r := if h : ∃ j, q₀ ≤ ⟪app U (v i), app V (v j)⟫ then h.choose else i
  have hτ (i) (hi : ∃ j, q₀ ≤ ⟪app U (v i), app V (v j)⟫) : q₀ ≤ ⟪app U (v i), app V (v (τ i))⟫ := by
    simp only [τ, dif_pos hi]; exact hi.choose_spec
  have huniq (i j k) (h1 : q₀ ≤ ⟪app U (v i), app V (v j)⟫) (h2 : q₀ ≤ ⟪app U (v i), app V (v k)⟫) : j = k := by
    by_contra hjk
    have h3 : ‖app V (v j) + app V (v k)‖ ^ 2 = 3 := by
      rw [← app_add, app_norm hV, norm_add_sq_real, hv, hv, hp j k hjk]; norm_num
    have h4 := (abs_le.mp (abs_real_inner_le_norm (app U (v i)) (app V (v j) + app V (v k)))).2
    rw [app_norm hU, hv, one_mul, inner_add_right] at h4
    nlinarith [norm_nonneg (app V (v j) + app V (v k))]
  refine ⟨I, τ, fun i hi => hτ i (Finset.mem_filter.mp hi).2, ?_⟩
  have hrow (i : Fin r) : ∑ j, meet a (app U (v i)) (app V (v j)) ≤ r * e + if i ∈ I then meet a (app U (v i)) (app V (v (τ i))) else 0 := by
    have hcard (s : Finset (Fin r)) : (s.card : ℝ) * e ≤ r * e := by
      refine mul_le_mul_of_nonneg_right ?_ he
      exact_mod_cast (Finset.card_le_univ s).trans (by simp)
    by_cases hi : ∃ j, q₀ ≤ ⟪app U (v i), app V (v j)⟫
    · rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩), ← Finset.add_sum_erase _ _ (Finset.mem_univ (τ i)), add_comm]
      refine add_le_add_left ((Finset.sum_le_card_nsmul _ _ e fun j hj => h i j ?_).trans ?_) _
      · by_contra hh
        exact Finset.ne_of_mem_erase hj (huniq i j (τ i) (not_lt.mp hh) (hτ i hi))
      · rw [nsmul_eq_mul]; exact hcard _
    · have hI : i ∉ I := fun hh => hi (Finset.mem_filter.mp hh).2
      rw [if_neg hI, add_zero]
      refine (Finset.sum_le_card_nsmul _ _ e fun j _ => h i j ?_).trans ?_
      · exact not_le.mp fun hh => hi ⟨j, hh⟩
      · rw [nsmul_eq_mul]; exact hcard _
  refine (Finset.sum_le_sum fun i _ => hrow i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter]
  ring

/-- One matched pair, against the inverse sine of its angle. -/
theorem pair_paid {a A c₀ q₀ n : ℝ} {d s : ℕ} (hs0 : s ≠ 0) (hs : r + s + 1 = d) (hA : 0 ≤ A) (hn : n * tail a ≤ A * d) (h0 : 0 < q₀)
    (h : ∀ α, 0 ≤ α → α * tail a ≤ A → ∀ {d : ℕ} {p q : Ev d}, ‖p‖ = 1 → ‖q‖ = 1 → q₀ ≤ ⟪p, q⟫ → ⟪p, q⟫ < 1 → α * meet a p q + Real.log (1 - ⟪p, q⟫ ^ 2) / 2 ≤ -c₀)
    {p q : Ev d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : q₀ ≤ ⟪p, q⟫) :
    ENNReal.ofReal (Real.exp (n * meet a p q)) ≤ ENNReal.ofReal (Real.exp ((r + 1) * A - c₀ * s)) * (ENNReal.ofReal √(1 - ⟪p, q⟫ ^ 2))⁻¹ ^ s := by
  have hle : ⟪p, q⟫ ≤ 1 := by have := (abs_le.mp (abs_real_inner_le_norm p q)).2; rwa [hp, hq, mul_one] at this
  rcases hle.eq_or_lt with h1 | h1
  · rw [h1, one_pow, sub_self, Real.sqrt_zero, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.top_pow hs0, ENNReal.mul_top (by simpa using Real.exp_pos _)]
    exact le_top
  have hpos : 0 < 1 - ⟪p, q⟫ ^ 2 := by nlinarith
  have hsq := Real.sqrt_pos.mpr hpos
  rw [← ENNReal.ofReal_inv_of_pos hsq, ← ENNReal.ofReal_pow (inv_pos.mpr hsq).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : (√(1 - ⟪p, q⟫ ^ 2))⁻¹ ^ s = Real.exp (-(s * (Real.log (1 - ⟪p, q⟫ ^ 2) / 2))) := by
    rw [← Real.log_sqrt hpos.le, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hsq, inv_pow]
  rw [e1, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have ht := tail_pos a
  have hm0 := meet_nonneg a p q
  have hm1 : meet a p q ≤ tail a := meet_le a hp
  have h2 := h (A / tail a) (div_nonneg hA ht.le) (by rw [div_mul_cancel₀ _ ht.ne']) hp hq hpq h1
  have h3 : n ≤ A / tail a * d := by rw [div_mul_eq_mul_div, le_div_iff₀ ht]; exact hn
  have h4 : A / tail a * meet a p q ≤ A := by rw [div_mul_eq_mul_div, div_le_iff₀ ht]; exact mul_le_mul_of_nonneg_left hm1 hA
  have h5 : (d:ℝ) = r + s + 1 := by exact_mod_cast hs.symm
  have h6 : n * meet a p q ≤ s * (A / tail a * meet a p q) + (r + 1) * (A / tail a * meet a p q) := by
    refine (mul_le_mul_of_nonneg_right h3 hm0).trans (le_of_eq ?_)
    rw [h5]; ring
  have h7 : (r + 1 : ℝ) * (A / tail a * meet a p q) ≤ (r + 1) * A := mul_le_mul_of_nonneg_left h4 (by positivity)
  have h8 : (s:ℝ) * (A / tail a * meet a p q) ≤ s * (-c₀ - Real.log (1 - ⟪p, q⟫ ^ 2) / 2) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)
  linarith

section Law
variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

/-- The exponential moment of the squared overlap. -/
theorem lap_moment (hr : 0 < r) {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (hσ : Projection.Rotation.Invariant σ) {V : Matrix (Fin d) (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    ∫⁻ U, ENNReal.ofReal (Real.exp (d * lap U V / (4 * r ^ 2))) ∂σ ≤ ENNReal.ofReal √2 := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hc (i : Fin r) : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U (EuclideanSpace.single i 1) := app_cont.comp (continuous_id.prodMk continuous_const)
  have h1 (U : Matrix (Fin d) (Fin r) ℝ) : ENNReal.ofReal (Real.exp (d * lap U V / (4 * r ^ 2))) ≤
      ∑ p : Fin r × Fin r, ENNReal.ofReal ((r ^ 2 : ℝ)⁻¹) * ENNReal.ofReal (Real.exp (1 / 4 * d * ⟪app U (EuclideanSpace.single p.1 1), app V (EuclideanSpace.single p.2 1)⟫ ^ 2)) := by
    have h2 := convexOn_exp.map_sum_le (t := (Finset.univ : Finset (Fin r × Fin r))) (w := fun _ => (r ^ 2 : ℝ)⁻¹)
      (p := fun p => 1 / 4 * d * ⟪app U (EuclideanSpace.single p.1 1), app V (EuclideanSpace.single p.2 1)⟫ ^ 2) (fun _ _ => by positivity)
      (by simp [Finset.card_univ]; field_simp) fun _ _ => trivial
    simp only [smul_eq_mul] at h2
    have e : ∑ p : Fin r × Fin r, (r ^ 2 : ℝ)⁻¹ * (1 / 4 * d * ⟪app U (EuclideanSpace.single p.1 1), app V (EuclideanSpace.single p.2 1)⟫ ^ 2) = d * lap U V / (4 * r ^ 2) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.sum_prod_type, lap]; field_simp
    rw [e] at h2
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun p _ => ENNReal.ofReal_mul (by positivity)
  refine (lintegral_mono h1).trans ?_
  have hm (p : Fin r × Fin r) : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => ENNReal.ofReal (Real.exp (1 / 4 * d * ⟪app U (EuclideanSpace.single p.1 1), app V (EuclideanSpace.single p.2 1)⟫ ^ 2)) :=
    (Continuous.measurable (by have := hc p.1; fun_prop) : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => Real.exp (1 / 4 * d * ⟪app U (EuclideanSpace.single p.1 1), app V (EuclideanSpace.single p.2 1)⟫ ^ 2)).ennreal_ofReal
  rw [lintegral_finsetSum _ fun p _ => (hm p).const_mul _]
  calc _ ≤ ∑ _p : Fin r × Fin r, ENNReal.ofReal ((r ^ 2 : ℝ)⁻¹) * ENNReal.ofReal √2 := by
        refine Finset.sum_le_sum fun p _ => ?_
        rw [lintegral_const_mul _ (hm p)]
        exact mul_le_mul_right (spread_even hσ (by simp) (by rw [app_norm hV]; simp) le_rfl) _
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        have : ((r * r : ℕ) : ℝ≥0∞) * ENNReal.ofReal ((r ^ 2 : ℝ)⁻¹) = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          rw [show ((r * r : ℕ) : ℝ) * (r ^ 2 : ℝ)⁻¹ = 1 by push_cast; field_simp, ENNReal.ofReal_one]
        rw [this, one_mul]
end Law

theorem tail_exp {a : ℝ} (ha : 1 ≤ a) : tail a ≤ Real.exp (-(a ^ 2 / 2)) := by
  have h1 := tail_le_phi (by linarith : 0 < a)
  have h2 : phi a / a ≤ phi a := div_le_self (phi_pos a).le ha
  refine h1.trans (h2.trans ?_)
  rw [phi_eq]
  refine mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ ?_)
  rw [Real.one_le_sqrt]
  have := Real.pi_gt_three; linarith

/-- The numbers for a far threshold. -/
theorem numbers (hr : 0 < r) {K : ℝ} (hK : 1 ≤ K) (C : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : ∀ᶠ a : ℝ in atTop,
    1 ≤ a ∧ K * √√(r * tail a) ^ 3 ≤ 1 ∧ √√(r * tail a) ^ 4 ≤ 1 / 2 ∧
      (Real.log a + Real.log (Real.log a) - C) * (r ^ 2 * Real.exp (-(a ^ 2 * δ)) + K * r * √√(r * tail a) ^ 2) ≤ ε := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  set η := min δ (1 / 4) with hη
  have hη0 : 0 < η := lt_min hδ (by norm_num)
  have hlim (e : ℝ) (he : 0 < e) : ∀ᶠ a : ℝ in atTop, a * Real.exp (-(η * a)) ≤ e := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hη0)
    filter_upwards [h1.eventually_le_const (mul_pos he hη0)] with a h2
    simp only [Function.comp, id, pow_one] at h2
    nlinarith
  filter_upwards [eventually_ge_atTop (max 1 (|C|)), hlim ((K * r)⁻¹ / 2) (by positivity), hlim (ε / (3 * (r ^ 2 + K * r ^ 2))) (by positivity), Real.tendsto_log_atTop.eventually_ge_atTop 1] with a h1 h2 h3 h4
  have ha : 1 ≤ a := (le_max_left _ _).trans h1
  have hC : |C| ≤ a := (le_max_right _ _).trans h1
  set q := √√(r * tail a) with hq
  have hrt : 0 ≤ r * tail a := mul_nonneg (by linarith) (tail_nonneg a)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q ^ 2 = √(r * tail a) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hE1 : Real.exp (-(a ^ 2 / 4)) ≤ Real.exp (-(η * a)) := Real.exp_le_exp.mpr (by
    have : η ≤ 1 / 4 := min_le_right _ _
    nlinarith)
  have hE2 : Real.exp (-(a ^ 2 * δ)) ≤ Real.exp (-(η * a)) := Real.exp_le_exp.mpr (by
    have : η ≤ δ := min_le_left _ _
    have h5 : η * a ≤ δ * a := by gcongr
    have h6 : δ * a ≤ δ * a ^ 2 := by gcongr; nlinarith
    linarith)
  set E := Real.exp (-(η * a)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hq2' : q ^ 2 ≤ r * E := by
    rw [hq2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    calc r * tail a ≤ r * Real.exp (-(a ^ 2 / 2)) := mul_le_mul_of_nonneg_left (tail_exp ha) (by linarith)
      _ ≤ r ^ 2 * Real.exp (-(a ^ 2 / 2)) := by gcongr; nlinarith
      _ = (r * Real.exp (-(a ^ 2 / 4))) ^ 2 := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
      _ ≤ _ := by gcongr
  have hEa : E ≤ a * E := le_mul_of_one_le_left hE0.le ha
  have hKr : 0 < K * r := by positivity
  have hKE : K * (r * E) ≤ 1 / 2 := by
    calc K * (r * E) = K * r * E := by ring
      _ ≤ K * r * ((K * r)⁻¹ / 2) := by gcongr; linarith
      _ = _ := by field_simp
  have hq2'' : q ^ 2 ≤ 1 / 2 := by nlinarith
  have hq1 : q ≤ 1 := by nlinarith
  refine ⟨ha, ?_, ?_, ?_⟩
  · have : q ^ 3 ≤ q ^ 2 := pow_le_pow_of_le_one hq0 hq1 (by norm_num)
    nlinarith
  · have : q ^ 4 = q ^ 2 * q ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg q]
  · have hl1 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hl2 : Real.log (Real.log a) ≤ a := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hA : Real.log a + Real.log (Real.log a) - C ≤ 3 * a := by linarith [neg_abs_le C]
    have hB : 0 ≤ r ^ 2 * Real.exp (-(a ^ 2 * δ)) + K * r * q ^ 2 := by positivity
    calc _ ≤ 3 * a * (r ^ 2 * E + K * r * (r * E)) := by gcongr
      _ = 3 * (r ^ 2 + K * r ^ 2) * (a * E) := by ring
      _ ≤ 3 * (r ^ 2 + K * r ^ 2) * (ε / (3 * (r ^ 2 + K * r ^ 2))) := by gcongr
      _ = ε := by field_simp

set_option maxHeartbeats 1000000 in
/-- **The second moment over pairs of frames.** -/
theorem frame_moment (hr : 0 < r) {v : Fin r → Ev r} (hli : LinearIndependent ℝ v) (hv : ∀ i, ‖v i‖ = 1) (hp : ∀ i j, i ≠ j → ⟪v i, v j⟫ = 1 / 2) :
    ∃ C₀ : ℝ, ∀ C ≥ C₀, ∀ᶠ a : ℝ in atTop, ∃ (f : Ev r → ℝ) (M : ℝ), Bdd f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ wide v a, f y = 0) ∧
      ∫ y, f y ∂(stdGaussian (Ev r)) = 1 ∧ 0 < M ∧ ∀ᶠ d : ℕ in atTop, ∀ n : ℝ, 0 ≤ n → n * tail a ≤ (Real.log a + Real.log (Real.log a) - C) * d →
        ∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ],
          Projection.Rotation.Invariant σ → ∀ᵐ V ∂σ, ∫⁻ U, ENNReal.ofReal (Real.exp (n * (∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1))) ∂σ ≤ ENNReal.ofReal M := by
  obtain ⟨D, hD1, hD⟩ := flag_small hli hv
  obtain ⟨K, hK, hw⟩ := reweight hr
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hD1' : (1:ℝ) ≤ D := by exact_mod_cast hD1
  set c₀ := Real.log D + 3 with hc₀
  have hc0 : 0 < c₀ := by have := Real.log_nonneg hD1'; linarith
  obtain ⟨q₀, C₀, hq1, hq2, hpaid⟩ := meet_paid c₀
  refine ⟨C₀, fun C hC => ?_⟩
  set ε : ℝ := (1 / 64) ^ 4 / (4 * r ^ 2) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; nlinarith
  filter_upwards [hpaid C hC, numbers hr hK C (δ := (1 - q₀) / 4) (by linarith) hε0] with a ⟨_, _, hA, _, hpay⟩ ⟨ha, hn1, hn2, hn3⟩
  set A := Real.log a + Real.log (Real.log a) - C with hAd
  set q := √√(r * tail a) with hq
  have ht := tail_pos a
  have hrt : 0 < r * tail a := mul_pos (by linarith) ht
  have hq0 : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hrt)
  have hq4 : q ^ 4 = r * tail a := by rw [show q ^ 4 = (q ^ 2) ^ 2 by ring, hq, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hrt.le]
  obtain ⟨f, hf, hf0, hf1, hf2, hf3⟩ := hw v hv a q ha hq0 hq4.ge hn1 hn2
  set M : ℝ := √2 + 2 ^ r * (r:ℝ) ^ r * Real.exp ((r + 1) * (A + c₀)) with hM
  refine ⟨f, M, hf, hf0, hf1, hf2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (r + 2), eventually_ge_atTop (r + 1 + ⌈(r + 1) * A / c₀⌉₊)] with d hd1 hd2 n hn0 hn _ _ σ _ hσ
  refine hσ.frame.mono fun V hV => ?_
  obtain ⟨s, hs⟩ : ∃ s, r + s + 1 = d := ⟨d - r - 1, by omega⟩
  have hs0 : s ≠ 0 := by omega
  have hsA : (r + 1) * A ≤ c₀ * s := by
    have h1 : ⌈(r + 1) * A / c₀⌉₊ ≤ s := by omega
    have h2 : (r + 1) * A / c₀ ≤ s := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hc0] at h2
    linarith
  have hdr : (d:ℝ) = r + s + 1 := by exact_mod_cast hs.symm
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  set w := Real.exp (-(a ^ 2 * ((1 - q₀) / 4))) with hw0
  have hwp : 0 < w := Real.exp_pos _
  have hq20 : 0 < q ^ 2 := by positivity
  have t1 : A * (K * r * q ^ 2) ≤ ε := le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hA.le) hn3
  have t2 : n * (K * q ^ 6) ≤ A * (K * r * q ^ 2) * d := by
    calc n * (K * q ^ 6) = n * (K * (q ^ 4 * q ^ 2)) := by ring
      _ = K * r * q ^ 2 * (n * tail a) := by rw [hq4]; ring
      _ ≤ K * r * q ^ 2 * (A * d) := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = _ := by ring
  let B (τ : Fin r → Fin r) (i : Fin r) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ≥0∞ := (ENNReal.ofReal √(1 - ⟪app U (v i), app V (v (τ i))⟫ ^ 2))⁻¹ ^ s
  set g := ENNReal.ofReal (Real.exp ((r + 1) * A - c₀ * s)) with hg
  have hg1 : g ≤ 1 := by
    rw [hg, ENNReal.ofReal_le_one, Real.exp_le_one_iff]; linarith
  have hBm (τ i) : Measurable (B τ i) := by
    refine (ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)).inv.pow_const s
    have : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U (v i) := app_cont.comp (continuous_id.prodMk continuous_const)
    fun_prop
  have hpoint : ∀ᵐ U ∂σ, ENNReal.ofReal (Real.exp (n * (∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1))) ≤
      ENNReal.ofReal (Real.exp (d * lap U V / (4 * r ^ 2))) + ∑ I : Finset (Fin r), ∑ τ : Fin r → Fin r, ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U := by
    refine hσ.frame.mono fun U hU => ?_
    obtain ⟨near, far⟩ := hf3 hU hV
    have hl := lap_nonneg U V
    rcases le_or_gt (√(lap U V)) ((1 / 64) ^ 2) with h1 | h1
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (le_add_of_nonneg_right zero_le)
      calc _ ≤ n * (K * q ^ 6 * lap U V) := mul_le_mul_of_nonneg_left (near h1) hn0
        _ = n * (K * q ^ 6) * lap U V := by ring
        _ ≤ ε * d * lap U V := mul_le_mul_of_nonneg_right (t2.trans (mul_le_mul_of_nonneg_right t1 hd0)) hl
        _ = (1 / 64) ^ 4 * (d * lap U V / (4 * r ^ 2)) := by rw [hε]; ring
        _ ≤ 1 * (d * lap U V / (4 * r ^ 2)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = _ := one_mul _
    have h2 : (1 / 64) ^ 4 ≤ lap U V := by
      have := pow_le_pow_left₀ (by norm_num) h1.le 2
      rw [Real.sq_sqrt hl] at this
      exact (le_of_eq (by norm_num)).trans this
    obtain ⟨I, τ, hI, hsum⟩ := match_pairs hv hp hU hV (a := a) (e := tail a * w) hq1 (by positivity) fun i j hij => by
      refine (meet_sum (by linarith) (by rw [app_norm hU, hv]) (by rw [app_norm hV, hv])).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ht.le)
      have h3 : max ⟪app U (v i), app V (v j)⟫ 0 ≤ q₀ := max_le hij.le (by linarith)
      nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h3)]
    have h4 : n * (∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1) ≤ ε * d + ∑ i ∈ I, n * meet a (app U (v i)) (app V (v (τ i))) := by
      calc _ ≤ n * (r ^ 2 * (tail a * w) + ∑ i ∈ I, meet a (app U (v i)) (app V (v (τ i))) + K * q ^ 6) :=
            mul_le_mul_of_nonneg_left (far.trans (add_le_add_left hsum _)) hn0
        _ = r ^ 2 * w * (n * tail a) + n * (K * q ^ 6) + ∑ i ∈ I, n * meet a (app U (v i)) (app V (v (τ i))) := by rw [← Finset.mul_sum]; ring
        _ ≤ r ^ 2 * w * (A * d) + A * (K * r * q ^ 2) * d + ∑ i ∈ I, n * meet a (app U (v i)) (app V (v (τ i))) := by gcongr
        _ = A * (r ^ 2 * w + K * r * q ^ 2) * d + ∑ i ∈ I, n * meet a (app U (v i)) (app V (v (τ i))) := by ring
        _ ≤ _ := by gcongr
    rcases I.eq_empty_or_nonempty with rfl | hne
    · refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) (le_add_of_nonneg_right zero_le)
      rw [Finset.sum_empty, add_zero] at h4
      refine h4.trans ?_
      calc ε * d = (1 / 64) ^ 4 * (d / (4 * r ^ 2)) := by rw [hε]; ring
        _ ≤ lap U V * (d / (4 * r ^ 2)) := by gcongr
        _ = _ := by ring
    · refine le_trans ?_ (le_add_of_nonneg_left zero_le)
      have h5 : ENNReal.ofReal (Real.exp (n * (∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1))) ≤ ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U := by
        calc _ ≤ ENNReal.ofReal (Real.exp (d + ∑ i ∈ I, n * meet a (app U (v i)) (app V (v (τ i))))) :=
              ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h4.trans (add_le_add_left (mul_le_of_le_one_left hd0 hε1) _)))
          _ = ENNReal.ofReal (Real.exp d) * ∏ i ∈ I, ENNReal.ofReal (Real.exp (n * meet a (app U (v i)) (app V (v (τ i))))) := by
              rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
          _ ≤ ENNReal.ofReal (Real.exp d) * ∏ i ∈ I, (g * B τ i U) := by
              refine mul_le_mul_right (Finset.prod_le_prod' fun i hi => ?_) _
              exact pair_paid hs0 hs hA.le hn (by linarith) hpay (by rw [app_norm hU, hv]) (by rw [app_norm hV, hv]) (hI i hi)
          _ = ENNReal.ofReal (Real.exp d) * (g ^ I.card * ∏ i ∈ I, B τ i U) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
          _ ≤ ENNReal.ofReal (Real.exp d) * (g * ∏ i ∈ I, B τ i U) := by
              refine mul_le_mul_right (mul_le_mul_left ?_ _) _
              exact pow_le_of_le_one zero_le hg1 (Finset.card_ne_zero.mpr hne)
          _ = _ := (mul_assoc _ _ _).symm
      refine h5.trans ?_
      refine le_trans ?_ (Finset.single_le_sum (f := fun I : Finset (Fin r) => ∑ τ : Fin r → Fin r, ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U) (fun _ _ => zero_le) (Finset.mem_univ I))
      exact Finset.single_le_sum (f := fun τ : Fin r → Fin r => ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U) (fun _ _ => zero_le) (Finset.mem_univ τ)
  have hPm (I : Finset (Fin r)) (τ : Fin r → Fin r) : Measurable fun U => ∏ i ∈ I, B τ i U := Finset.measurable_prod _ fun i _ => hBm τ i
  have hsecond (I : Finset (Fin r)) (τ : Fin r → Fin r) : ∫⁻ U, ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U ∂σ ≤ ENNReal.ofReal (Real.exp ((r + 1) * (A + c₀))) := by
    rw [lintegral_const_mul _ (hPm I τ)]
    refine (mul_le_mul_right (hD hs hσ (fun j => app V (v (τ j))) (fun j => by rw [app_norm hV, hv]) I) _).trans ?_
    have e1 : (D : ℝ≥0∞) ^ d = ENNReal.ofReal (Real.exp (d * Real.log D)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by linarith), ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_coe_nnreal]
    rw [e1, hg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have e2 : Real.log D = c₀ - 3 := by rw [hc₀]; ring
    have e3 : (s:ℝ) = d - r - 1 := by linarith
    rw [e2, e3]; nlinarith
  have hlm : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => ENNReal.ofReal (Real.exp (d * lap U V / (4 * r ^ 2))) := by
    have hc (i : Fin r) : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U (EuclideanSpace.single i 1) := app_cont.comp (continuous_id.prodMk continuous_const)
    have : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => lap U V := by unfold lap; fun_prop
    exact (Continuous.measurable (by fun_prop) : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => Real.exp (d * lap U V / (4 * r ^ 2))).ennreal_ofReal
  refine (lintegral_mono_ae hpoint).trans ?_
  rw [lintegral_add_left hlm, lintegral_finsetSum _ fun I _ => Finset.measurable_sum _ fun τ _ => (hPm I τ).const_mul _]
  have hcount : ∑ I : Finset (Fin r), ∫⁻ U, ∑ τ : Fin r → Fin r, ENNReal.ofReal (Real.exp d) * g * ∏ i ∈ I, B τ i U ∂σ ≤ ENNReal.ofReal (2 ^ r * (r:ℝ) ^ r * Real.exp ((r + 1) * (A + c₀))) := by
    calc _ ≤ ∑ _I : Finset (Fin r), ∑ _τ : Fin r → Fin r, ENNReal.ofReal (Real.exp ((r + 1) * (A + c₀))) := by
          refine Finset.sum_le_sum fun I _ => ?_
          rw [lintegral_finsetSum _ fun τ _ => (hPm I τ).const_mul _]
          exact Finset.sum_le_sum fun τ _ => hsecond I τ
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by linarith), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
          simp [Finset.card_univ, mul_assoc]
  rw [hM, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (lap_moment hr hσ hV) hcount
end Multi
#print axioms Multi.lap_moment
#print axioms Multi.frame_moment
