import Lower
/-! The same lower bound for the restricted threshold. For every schedule there is a price that
doubles on a short interval and makes the nearest point displacement too expensive. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The correlation with the remaining covariance only depends on its trace. -/
theorem corrAt_trace (hr : 0 < r) (t : ℝ) {Q : Mt r} (hQ : Q.IsHermitian) : corrAt Δ t Q = Q.trace * corr Δ t := by
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hE := push_even Δ t
  have hp (l) := (push_tame Δ t l).memLp
  have hid : MemLp (fun z : Ev r => z) 2 (stdGaussian (Ev r)) := IsGaussian.memLp_two_id
  have hn (l) : MemLp (Δ.near t l) 2 (stdGaussian (Ev r)) := hid.add (hp l)
  have h1 := family_scalar Δ hr (X := Δ.push t) hp (τ := fun i j => flip Δ i j) (flip_law Δ) (fun i j l a => hE i j l a) Q
  have h2 := family_scalar Δ hr (X := Δ.near t) hn (τ := fun i j => flip Δ i j) (flip_law Δ)
    (fun i j l a => by simp only [Simplex.near]; rw [hE i j l a, map_add]) Q
  have h3 := family_scalar Δ hr (X := fun _ (z : Ev r) => z) (fun _ => hid) (τ := fun i j => flip Δ i j) (flip_law Δ) (fun i j l a => rfl) Q
  have hsym (x y : Ev r) : ⟪x, act Q y⟫ = ⟪y, act Q x⟫ := by rw [← act_symm hQ, real_inner_comm]
  have e1 (l) : (Q * second (stdGaussian (Ev r)) (Δ.near t l)).trace = (Q * second (stdGaussian (Ev r)) (Δ.push t l)).trace +
      (Q * second (stdGaussian (Ev r)) fun z : Ev r => z).trace + 2 * ∫ z, ⟪Δ.push t l z, act Q z⟫ ∂(stdGaussian (Ev r)) := by
    rw [trace_second (hn l), trace_second (hp l), trace_second hid, ← integral_const_mul]
    have i1 := ip_int (hp l) (MemLp.act' (hp l) Q)
    have i2 := ip_int hid (MemLp.act' hid Q)
    have i3 := (ip_int (hp l) (MemLp.act' hid Q)).const_mul 2
    have z1 := integral_add i1 i2
    have z2 := integral_add (i1.add i2) i3
    simp only [Pi.add_apply] at z1 z2
    rw [← z1, ← z2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Simplex.near, map_add, inner_add_left, inner_add_right]
    rw [hsym z (Δ.push t l z)]; ring
  have e2 (l) : ∫ z, ‖Δ.near t l z‖ ^ 2 ∂(stdGaussian (Ev r)) = ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) +
      ∫ z : Ev r, ‖z‖ ^ 2 ∂(stdGaussian (Ev r)) + 2 * ∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)) := by
    rw [← integral_const_mul]
    have i3 := (push_corr_int Δ t l).const_mul 2
    have z1 := integral_add (hp l).integrable_norm_pow' hid.integrable_norm_pow'
    have z2 := integral_add ((hp l).integrable_norm_pow'.add hid.integrable_norm_pow') i3
    simp only [Pi.add_apply] at z1 z2
    rw [← z1, ← z2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Simplex.near]
    rw [norm_add_sq_real, real_inner_comm]; ring
  simp_rw [e1, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  simp_rw [e2, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  have h4 : ∑ l, ∫ z, ⟪Δ.push t l z, act Q z⟫ ∂(stdGaussian (Ev r)) = Q.trace * ((∑ l, ∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r))) / r) := by
    have h5 : Q.trace * ((∑ l, ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) + ∑ _l : Fin (r + 1), ∫ z : Ev r, ‖z‖ ^ 2 ∂(stdGaussian (Ev r)) +
        2 * ∑ l, ∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r))) / r) = Q.trace * ((∑ l, ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r))) / r) +
        Q.trace * ((∑ _l : Fin (r + 1), ∫ z : Ev r, ‖z‖ ^ 2 ∂(stdGaussian (Ev r))) / r) + 2 * (Q.trace * ((∑ l, ∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r))) / r)) := by ring
    rw [h5] at h2
    linarith
  rw [corrAt, corr, Finset.sum_neg_distrib, Finset.sum_neg_distrib, h4]
  ring

section Ramp
variable {s s' : ℝ}

/-- A price that grows from one to two between two dates. -/
def ramp (r : ℕ) (h0 : 0 ≤ s) (h : s < s') : Price r where
  K t := (1 + part ((t - s) / (s' - s))) • 1
  pos := by
    have : part ((0 - s) / (s' - s)) = 0 := part_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    rw [this, add_zero, one_smul]; exact PosDef.one
  mono x y _ hxy _ := by
    rw [← sub_smul]
    refine PosSemidef.one.smul ?_
    have := part_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy s) (sub_pos.mpr h).le)
    linarith
  cont := ((continuous_const.add (part_continuous.comp ((continuous_id.sub continuous_const).div_const _))).smul continuous_const).continuousOn

/-- The size of the price. -/
def rise (s s' t : ℝ) : ℝ := part ((t - s) / (s' - s))

theorem rise_low {t : ℝ} (h : s < s') (ht : t ≤ s) : rise s s' t = 0 :=
  part_of_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
theorem rise_high {t : ℝ} (h : s < s') (ht : s' ≤ t) : rise s s' t = 1 := part_of_ge ((one_le_div (sub_pos.mpr h)).mpr (by linarith))
theorem rise_mono (h : s < s') : Monotone (rise s s') := fun _ _ hxy =>
  part_mono (div_le_div_of_nonneg_right (sub_le_sub_right hxy s) (sub_pos.mpr h).le)

variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C (coin r) μ)

theorem ramp_grid (h0 : 0 ≤ s) (h : s < s') (D : Ω → Ev r) (n : ℕ) : Y.grid (ramp r h0 h) D n = (second μ D).trace +
    ∑ j ∈ Finset.range n, (rise s s' (((j + 1 : ℕ) : ℝ) / n) - rise s s' ((j:ℝ) / n)) * (Y.res D ((j:ℝ) / n)).trace := by
  rw [Y.grid_split]
  have e (t : ℝ) : (ramp r h0 h).K t = (1 + rise s s' t) • 1 := rfl
  simp_rw [e, ← sub_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul, add_sub_add_left_eq_sub]
  rw [rise_low h h0, add_zero, one_mul]

theorem rise_sum (h0 : 0 ≤ s) (h : s < s') (h1 : s' ≤ 1) {n : ℕ} (hn : 0 < n) :
    ∑ j ∈ Finset.range n, (rise s s' (((j + 1 : ℕ) : ℝ) / n) - rise s s' ((j:ℝ) / n)) = 1 := by
  rw [Finset.sum_range_sub (fun j : ℕ => rise s s' ((j:ℝ) / n)), frac_last hn, rise_high h h1]
  simp [rise_low h h0]

/-- A price that grows between two dates charges the residual at the second. -/
theorem ramp_cost (h0 : 0 ≤ s) (h : s < s') (h1 : s' ≤ 1) {D : Ω → Ev r} (hD : MemLp D 2 μ) :
    (second μ D).trace + (Y.res D s').trace ≤ Y.cost (ramp r h0 h) D := by
  refine le_ciInf fun n => ?_
  rw [ramp_grid]
  refine add_le_add le_rfl ?_
  rw [← one_mul (Y.res D s').trace, ← rise_sum h0 h h1 (Nat.succ_pos n), Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hstep := frac_mono (n + 1) (Nat.le_succ j)
  rcases le_total s' ((j:ℝ) / ((n + 1 : ℕ) : ℝ)) with h2 | h2
  · have h3 : rise s s' (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := rise_high h (h2.trans hstep)
    have h4 : rise s s' ((j:ℝ) / ((n + 1 : ℕ) : ℝ)) = 1 := rise_high h h2
    show (rise s s' (((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) - rise s s' ((j:ℝ) / ((n + 1 : ℕ) : ℝ))) * _ ≤ _
    rw [h3, h4, sub_self, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (rise_mono h hstep))
    have := Y.res_anti hD (M := 1) PosSemidef.one h2
    rwa [Matrix.one_mul, Matrix.one_mul] at this

include Y in
/-- Its budget is at most the budget of a jump at an earlier date. -/
theorem ramp_budget {s₀ : ℝ} (h00 : 0 ≤ s₀) (hs : s₀ < s) (h0 : 0 ≤ s) (h : s < s') (h1 : s' ≤ 1) :
    budget C (ramp r h0 h) ≤ r + (1 - C.S s₀).trace := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (s - s₀))
  have hd : 0 < s - s₀ := sub_pos.mpr hs
  have hn0 : (0:ℝ) < n := (one_div_pos.mpr hd).trans hn
  have hn' : 0 < n := by exact_mod_cast hn0
  refine (budget_le_grid _ hn').trans ?_
  have hB := B_L Y
  rw [budGrid_eq Y _ hn', ramp_grid, second_last, Matrix.trace_one, Fintype.card_fin]
  refine add_le_add le_rfl ?_
  have hs1 : (1 - C.S s₀).trace = (∑ j ∈ Finset.range n, (rise s s' (((j + 1 : ℕ) : ℝ) / n) - rise s s' ((j:ℝ) / n))) * (1 - C.S s₀).trace := by
    rw [rise_sum h0 h h1 hn', one_mul]
  rw [hs1, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hstep := frac_mono n (Nat.le_succ j)
  rcases le_total (((j + 1 : ℕ) : ℝ) / n) s with h2 | h2
  · rw [rise_low h h2, rise_low h (hstep.trans h2), sub_self, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (rise_mono h hstep))
    have h3 : s₀ ≤ (j:ℝ) / n := by
      have h4 : ((j + 1 : ℕ) : ℝ) / n = (j:ℝ) / n + 1 / n := by push_cast; ring
      have h5 : 1 / (n:ℝ) < s - s₀ := by rw [div_lt_iff₀ hn0]; rw [div_lt_iff₀ hd] at hn; linarith
      linarith
    have h4 := Y.res_anti hB (M := 1) PosSemidef.one h3
    rw [Matrix.one_mul, Matrix.one_mul, res_last Y h00 (by linarith)] at h4
    exact h4
end Ramp

/-- Dates at which the remaining covariance has a given trace. -/
theorem date_exists (C : Clock r) (hC : C.S 0 = 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ r) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (1 - C.S s).trace = q := by
  have hc : ContinuousOn (fun s => (1 - C.S s).trace) (Icc 0 1) := (continuous_id.matrix_trace).comp_continuousOn (continuousOn_const.sub C.cont)
  have h := intermediate_value_Icc' (zero_le_one' ℝ) hc
  have e0 : (1 - C.S 0).trace = r := by rw [hC, sub_zero, Matrix.trace_one, Fintype.card_fin]
  have e1 : (1 - C.S 1).trace = 0 := by rw [C.last, sub_self, Matrix.trace_zero]
  rw [e0, e1] at h
  obtain ⟨s, hs, h2⟩ := h ⟨h0, h1⟩
  exact ⟨s, hs.1, hs.2, h2⟩

theorem trace_anti (C : Clock r) {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : (1 - C.S t).trace ≤ (1 - C.S s).trace := by
  have := (C.mono s t h0 h h1).trace_nonneg
  rw [Matrix.trace_sub] at this ⊢
  rw [Matrix.trace_sub]; linarith

theorem settle {c d q b ρ s κ : ℝ} (hc : 0 < c) (hd : 0 < d) (h1 : d + c ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1 / 2) (hρ : 1 ≤ ρ)
    (hs : 3 * b * s ≤ d) (hκ : κ = q * d / (16 * ρ)) :
    (c + κ) * (ρ + q) ≤ ρ * c + q * (1 - d / 8) * (c + d) - (1 / 2 + 1 ^ 2) * (b * (q * (1 - d / 8) * s)) := by
  have hqd := mul_pos hq hd
  have e2 : κ * (ρ + q) ≤ q * d / 8 := by
    rw [hκ, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have : ρ + q ≤ 2 * ρ := by linarith
    linarith [mul_le_mul_of_nonneg_left this hqd.le]
  have hq' : 0 ≤ q * (1 - d / 8) := mul_nonneg hq.le (by linarith)
  have hk := mul_le_mul_of_nonneg_left hs hq'
  have e3 : q * d * (c / 8 + 1 / 8 + d / 16) ≤ q * d * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hqd.le
  linarith

variable (hr : 0 < r) (Z : Paths r)

/-- **The restricted lower bound at negative margins**, in terms of the two constants. -/
theorem res_ge_cube {t : ℝ} (ht : t < 0) : base Δ t + lowC r * (corr Δ t - base Δ t) ^ 3 ≤ deltaRes Δ hr Z t := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hc0 := base_pos Δ hr t
  set d := corr Δ t - base Δ t with hd
  have hd0 : 0 < d := by have := mul_pos (neg_pos.mpr ht) (raise_pos Δ hr t); rw [hd, base_corr]; linarith
  have hd1 : d + base Δ t ≤ 1 := by linarith [corr_le Δ hr t]
  set b := bend r with hb
  have hb0 : 0 ≤ b := bend_nonneg r
  have hden : 0 < 2 + 9 * b ^ 2 := by positivity
  obtain ⟨q, hqd⟩ : ∃ q, q = d ^ 2 / (2 + 9 * b ^ 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hqd]; positivity
  have hd2 : d ^ 2 ≤ 1 := pow_le_one₀ hd0.le (by linarith)
  have hq1 : q ≤ 1 / 2 := by rw [hqd, div_le_iff₀ hden]; nlinarith [sq_nonneg b]
  have hbe : 3 * b * Real.sqrt q ≤ d := by
    refine le_of_sq_le_sq ?_ hd0.le
    rw [mul_pow, Real.sq_sqrt hq0.le, hqd, ← mul_div_assoc, div_le_iff₀ hden]
    nlinarith [sq_nonneg b, sq_nonneg d]
  have hκ : lowC r * d ^ 3 = q * d / (16 * r) := by rw [hqd, lowC, ← hb]; field_simp
  have hp : 0 ≤ base Δ t + lowC r * d ^ 3 := add_nonneg hc0.le (mul_nonneg (lowC_pos hr).le (by positivity))
  have main : Real.sqrt (base Δ t + lowC r * d ^ 3) ≤ (resGame Δ hr Z).root t := by
    refine le_ciInf fun C => ?_
    obtain ⟨s₀, a0, a1, a2⟩ := date_exists C.1 C.2 hq0.le (by linarith)
    have hq'0 : 0 < q * (1 - d / 8) := mul_pos hq0 (by linarith)
    have hq'1 : q * (1 - d / 8) < q := mul_lt_of_lt_one_right hq0 (by linarith)
    obtain ⟨s', b0, b1, b2⟩ := date_exists C.1 C.2 hq'0.le (by linarith)
    have hss : s₀ < s' := by
      by_contra! hle
      have := trace_anti C.1 b0 hle a1
      rw [a2, b2] at this; linarith
    have m0 : s₀ < (s₀ + s') / 2 := by linarith
    have m1 : (s₀ + s') / 2 < s' := by linarith
    have m2 : 0 ≤ (s₀ + s') / 2 := by linarith
    refine le_trans ?_ ((resGame Δ hr Z).below C (ramp r m2 m1) t)
    show _ ≤ (trial (Z.flow C) (ramp r m2 m1) Δ hr).price t
    refine le_csInf ((trial (Z.flow C) (ramp r m2 m1) Δ hr).feasible t) ?_
    rintro _ ⟨D, hD, rfl⟩
    have hV := budget_pos (C := C.1) (ramp r m2 m1) hr
    rw [size, ← Real.sqrt_div ((Z.flow C).cost_nonneg _ hD.2.1)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hV]
    have c1 := ramp_cost (Z.flow C) m2 m1 b1 hD.2.1
    have c2 := ramp_budget (Z.flow C) a0 m0 m2 m1 b1
    rw [a2] at c2
    have c3 := date_low Δ (Z.flow C) C.2 b0 b1 (by rw [b2]; linarith) zero_le_one le_rfl hr hD
    have c4 : ∫ ω, ‖(D - (Z.μ C)[D | (Z.flow C).F s']) ω‖ ^ 2 ∂(Z.μ C) = ((Z.flow C).res D s').trace :=
      (trace_norm (res_memLp ((Z.flow C).F.le s') hD.2.1)).symm
    rw [corrAt_trace Δ hr t (next_psd b0 b1).1, loss, b2, c4, ← trace_norm hD.2.1, one_mul, one_mul] at c3
    refine (mul_le_mul_of_nonneg_left c2 hp).trans (le_trans ?_ c1)
    refine le_trans ?_ c3
    have hsq : 3 * b * Real.sqrt (q * (1 - d / 8)) ≤ d := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq'1.le) (by positivity)).trans hbe
    have e1 : corr Δ t = base Δ t + d := by rw [hd]; ring
    rw [e1, ← hb]
    exact settle hc0 hd0 hd1 hq0 hq1 hr' hsq hκ
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) main 2
  rwa [Real.sq_sqrt hp] at h4

/-- **The restricted threshold is strictly larger than the mean squared distance at every negative margin.** -/
theorem res_gt_base {t : ℝ} (ht : t < 0) : base Δ t < deltaRes Δ hr Z t := by
  have hd0 : 0 < corr Δ t - base Δ t := by have := mul_pos (neg_pos.mpr ht) (raise_pos Δ hr t); rw [base_corr]; linarith
  exact (lt_add_of_pos_right _ (mul_pos (lowC_pos hr) (pow_pos hd0 3))).trans_le (res_ge_cube Δ hr Z ht)
end Multi
#print axioms Multi.res_ge_cube
#print axioms Multi.res_gt_base
