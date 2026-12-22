import Convex
import Gain
import Lower
/-! **The cubic upper bound for the restricted threshold.** A slightly smoothed nearest point
displacement is feasible on the straight schedule for every price. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The residual in terms of two Gaussian vectors with covariances `q` and `1 - q`. -/
theorem spread_guess (t : ℝ) (l : Fin (r + 1)) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ∫ p : Ev r × Ev r, ‖Δ.push t l (p.1 + p.2) - guess Δ ((1 - q) • 1) t l p.1‖ ^ 2 ∂((gau (q • 1)).prod (gau ((1 - q) • 1))) = spread (Δ.push t l) q := by
  have m1 : Measurable fun x : Ev r => Real.sqrt q • x := measurable_const_smul _
  have m2 : Measurable fun x : Ev r => Real.sqrt (1 - q) • x := measurable_const_smul _
  have hg (x : Ev r) : guess Δ ((1 - q) • 1) t l (Real.sqrt q • x) = aver (Δ.push t l) q x := by
    have hc : Continuous fun w : Ev r => Δ.push t l (Real.sqrt q • x + w) := Δ.push_cont.comp (continuous_const.add continuous_id)
    rw [guess, gau_scale (sub_nonneg.mpr h1)]
    exact integral_map m2.aemeasurable hc.aestronglyMeasurable
  have hm : Measurable fun p : Ev r × Ev r => ‖Δ.push t l (p.1 + p.2) - guess Δ ((1 - q) • 1) t l p.1‖ ^ 2 :=
    ((Δ.push_cont.measurable.comp (measurable_fst.add measurable_snd)).sub ((guess_meas Δ _ t l).comp measurable_fst)).norm.pow_const 2
  rw [gau_scale h0, gau_scale (sub_nonneg.mpr h1), Measure.map_prod_map _ _ m1 m2, integral_map (m1.prodMap m2).aemeasurable hm.aestronglyMeasurable, spread]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [Prod.map, hg, dev, mix]

/-- The constant of the bends on the straight schedule. -/
def lineBend (r : ℕ) : ℝ := 2⁻¹ * bend r * (r * Real.sqrt r)

theorem lineBend_nonneg (r : ℕ) : 0 ≤ lineBend r := by have := bend_nonneg r; unfold lineBend; positivity

/-- The mean residual from below. -/
theorem spread_low (hr : 0 < r) (t : ℝ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hq : r * (1 - q) ≤ 1 / 2) :
    (1 - q) * (r * corr Δ t) - lineBend r * ((1 - q) * Real.sqrt (1 - q)) ≤ ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push t l) q := by
  have hS : (q • (1 : Mt r)).PosSemidef := PosSemidef.one.smul h0
  have hQ : ((1 - q) • (1 : Mt r)).PosSemidef := PosSemidef.one.smul (sub_nonneg.mpr h1)
  have hSQ : q • (1 : Mt r) + (1 - q) • 1 = 1 := by rw [← add_smul, add_sub_cancel, one_smul]
  have htr : ((1 - q) • (1 : Mt r)).trace = r * (1 - q) := by rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]
  have h2 (l : Fin (r + 1)) : -(∫ z, ⟪Δ.push t l z, act ((1 - q) • 1) z⟫ ∂(stdGaussian (Ev r))) - lineBend r * ((1 - q) * Real.sqrt (1 - q)) ≤ spread (Δ.push t l) q := by
    rw [← spread_guess Δ t l h0 h1]
    refine le_trans ?_ (guess_low Δ hS hQ hSQ t l)
    have h3 := kink_small Δ hS hQ hSQ (by rw [htr]; exact hq) t le_rfl zero_le_one l
    rw [htr, Real.sqrt_mul (Nat.cast_nonneg r)] at h3
    have h4 : bend r * (r * (1 - q) * (Real.sqrt r * Real.sqrt (1 - q))) = 2 * (lineBend r * ((1 - q) * Real.sqrt (1 - q))) := by rw [lineBend]; ring
    rw [h4] at h3
    linarith
  have h5 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => h2 l
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
  push_cast at h5
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  rw [mul_sub, inv_mul_cancel_left₀ (by positivity)] at h6
  have h7 := corrAt_scalar Δ hr t (1 - q)
  rw [corrAt] at h7
  rw [h7] at h6
  exact h6

/-- The mean residual from above, with the loss near the facets. -/
theorem spread_high (hr : 0 < r) : ∃ κ > 0, ∀ t q : ℝ, |t| ≤ 1 → 1 / 4 ≤ q → q < 1 →
    ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push t l) q ≤ (1 - q) * (r * corr Δ t) - κ * ((1 - q) * Real.sqrt (1 - q)) := by
  choose j hj using other hr
  choose κ hκ h using fun l => spread_gain Δ (hj l)
  refine ⟨((r:ℝ) + 1)⁻¹ * ∑ l, κ l, mul_pos (by positivity) (Finset.sum_pos (fun l _ => hκ l) Finset.univ_nonempty), fun t q h1 h2 h3 => ?_⟩
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have h4 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => h l t q h1 h2 h3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  refine h5.trans (le_of_eq ?_)
  rw [corr, mul_inv_cancel_left₀ hr']; ring

/-- The smoothed displacement. -/
def bent (u q : ℝ) (l : Fin (r + 1)) : Ev r → Ev r := mild (Δ.push u l) q

theorem bent_tame (u q : ℝ) (l : Fin (r + 1)) : Tame (bent Δ u q l) := mild_tame (push_short Δ u l) q

theorem bent_even (u q : ℝ) : Even Δ (bent Δ u q) := by
  intro i j l z
  have h1 (x g : Ev r) : mix q (flip Δ i j x) (flip Δ i j g) = flip Δ i j (mix q x g) := by simp only [mix, map_add, map_smul]
  rw [bent, bent, mild, mild, map_smul]
  congr 1
  rw [aver, aver, ← (flip_law Δ i j).integral_comp' (f := (flip Δ i j).toHomeomorph.toMeasurableEquiv)]
  have h2 : ∀ g, Δ.push u (Equiv.swap i j l) (mix q (flip Δ i j z) ((flip Δ i j).toHomeomorph.toMeasurableEquiv g)) = flip Δ i j (Δ.push u l (mix q z g)) := fun g => by
    rw [← push_even Δ u i j l, ← h1]; rfl
  simp_rw [h2]
  exact (flip Δ i j).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (((push_tame Δ u l).slice q z).integrable one_le_two)

/-- The smoothed displacement meets a margin. -/
theorem bent_mem (u : ℝ) {q : ℝ} (hq : 0 < q) (l : Fin (r + 1)) (z : Ev r) : z + bent Δ u q l z ∈ Δ.cone l (u / Real.sqrt q) := by
  intro j hj
  have hs := Real.sqrt_pos.mpr hq
  have i1 := ((push_tame Δ u l).slice q z).integrable one_le_two
  have i2 : Integrable (fun g : Ev r => mix q z g) (stdGaussian (Ev r)) := (integrable_const _).add (id_int.smul (Real.sqrt (1 - q)))
  have e1 : ∫ g, mix q z g ∂(stdGaussian (Ev r)) = Real.sqrt q • z := by
    have z1 := integral_add (μ := stdGaussian (Ev r)) (integrable_const (Real.sqrt q • z)) ((id_int (E := Ev r)).smul (Real.sqrt (1 - q)))
    have z2 : ∫ x : Ev r, x ∂(stdGaussian (Ev r)) = 0 := integral_id_stdGaussian
    have z3 : ∫ x : Ev r, Real.sqrt (1 - q) • x ∂(stdGaussian (Ev r)) = 0 := by rw [integral_smul, z2, smul_zero]
    have z4 : ∫ _ : Ev r, Real.sqrt q • z ∂(stdGaussian (Ev r)) = Real.sqrt q • z := by rw [integral_const, probReal_univ, one_smul]
    refine Eq.trans z1 ?_
    rw [z4]
    exact (congrArg _ z3).trans (add_zero _)
  have e2 : ∫ g, Δ.near u l (mix q z g) ∂(stdGaussian (Ev r)) = Real.sqrt q • (z + bent Δ u q l z) := by
    have z1 := integral_add i2 i1
    rw [e1] at z1
    rw [bent, mild, smul_add, smul_inv_smul₀ hs.ne']
    exact z1
  have h1 : u ≤ ⟪Real.sqrt q • (z + bent Δ u q l z), Δ.dir l j⟫ := by
    have i3 : Integrable (fun g => Δ.near u l (mix q z g)) (stdGaussian (Ev r)) := i2.add i1
    rw [← e2, real_inner_comm, ← integral_inner i3]
    have h2 := integral_mono (integrable_const (μ := stdGaussian (Ev r)) u) (i3.const_inner (Δ.dir l j)) fun g => by
      have := Δ.near_mem (t := u) (l := l) (mix q z g) j hj
      rw [real_inner_comm] at this; exact this
    rw [integral_const, probReal_univ, one_smul] at h2
    exact h2
  rw [real_inner_smul_left] at h1
  rw [div_le_iff₀ hs]; linarith

theorem lift_up {t : ℝ} (ht : t ≤ 0) (l : Fin (r + 1)) (z : Ev r) : Δ.lift t l z ≤ Δ.lift 0 l z := by
  refine Δ.lift_le ?_
  conv_rhs => rw [← Δ.lift_eq z]
  refine Finset.sum_le_sum fun j _ => max_le_max ?_ le_rfl
  simp only [Simplex.gap]; linarith

theorem raise_up {t : ℝ} (ht : t ≤ 0) : raise Δ t ≤ raise Δ 0 :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ =>
    integral_mono (lift_int Δ t l) (lift_int Δ 0 l) (lift_up Δ ht l)) (by positivity)) (by positivity)

/-- The mean length of a Gaussian vector. -/
def len (r : ℕ) : ℝ := ∫ z : Ev r, ‖z‖ ∂(stdGaussian (Ev r))

theorem push_move (t u : ℝ) (l : Fin (r + 1)) (z : Ev r) : ‖Δ.push u l z‖ ≤ ‖Δ.push t l z‖ + |u - t| := by
  have h1 := Δ.cone_shift (b := u - t) (Δ.near_mem (t := t) (l := l) z)
  rw [add_sub_cancel] at h1
  have h2 := Δ.push_least h1 z
  have h3 : ‖Δ.push u l z‖ ≤ ‖Δ.near t l z + (u - t) • Δ.v l - z‖ := le_of_sq_le_sq (by linarith [sq_nonneg ‖Δ.near t l z + (u - t) • Δ.v l - Δ.near u l z‖]) (norm_nonneg _)
  have h4 : Δ.near t l z + (u - t) • Δ.v l - z = Δ.push t l z + (u - t) • Δ.v l := by simp only [Simplex.near]; abel
  rw [h4] at h3
  refine h3.trans ((norm_add_le _ _).trans (add_le_add le_rfl ?_))
  rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (Δ.vertex_le l)

/-- The mean squared distance is Lipschitz near zero. -/
theorem base_move (hr : 0 < r) {t u : ℝ} (ht : |t| ≤ 1) (hu : |u - t| ≤ 1) : base Δ u ≤ base Δ t + (2 * len r + 3) * |u - t| := by
  set e := |u - t| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have hlen : 0 ≤ len r := integral_nonneg fun _ => norm_nonneg _
  have h (l : Fin (r + 1)) : ∫ z, ‖Δ.push u l z‖ ^ 2 ∂(stdGaussian (Ev r)) - ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) ≤ (2 * len r + 3) * e := by
    have i0 : Integrable (fun z : Ev r => ‖z‖) (stdGaussian (Ev r)) := id_int.norm
    have i1 : Integrable (fun z : Ev r => 2 * e * ‖z‖ + 3 * e) (stdGaussian (Ev r)) := (i0.const_mul _).add (integrable_const _)
    rw [← integral_sub (norm_int_sq Δ u l) (norm_int_sq Δ t l)]
    refine (integral_mono ((norm_int_sq Δ u l).sub (norm_int_sq Δ t l)) i1 fun z => ?_).trans (le_of_eq ?_)
    · have a1 := pow_le_pow_left₀ (norm_nonneg _) (push_move Δ t u l z) 2
      have a2 := push_size Δ t l z
      have a3 : 2 * e * ‖Δ.push t l z‖ ≤ 2 * e * (‖z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have a4 : e ^ 2 ≤ e := by rw [sq]; exact mul_le_of_le_one_left he0 hu
      simp only [Pi.sub_apply]
      rw [← he] at a1
      nlinarith
    · rw [integral_add (i0.const_mul _) (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul, len]; ring
  have h2 := mean_le h
  rw [Finset.sum_sub_distrib, mul_sub] at h2
  have hr1 : (r:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hr)
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ (r:ℝ)⁻¹)
  have h4 : (r:ℝ)⁻¹ * ((2 * len r + 3) * e) ≤ 1 * ((2 * len r + 3) * e) := mul_le_mul_of_nonneg_right hr1 (by positivity)
  rw [base_eq, base_eq]
  rw [mul_sub] at h3
  linarith

/-- The mean square of the smoothed displacement. -/
theorem bent_mean (hr : 0 < r) {u q : ℝ} (hu : u ≤ 0) (hq0 : 3 / 4 ≤ q) (hq1 : q < 1) (hq : r * (1 - q) ≤ 1 / 2) :
    ((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, ‖bent Δ u q l z‖ ^ 2 ∂(stdGaussian (Ev r)) ≤ (base Δ u + 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q))) * r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hq0' : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hle : base Δ u ≤ corr Δ u := by rw [base_corr]; linarith [mul_nonpos_of_nonpos_of_nonneg hu (raise_nonneg Δ u)]
  have h2 (l : Fin (r + 1)) := mild_norm (push_short Δ u l) hq0' hq1.le
  have h2' : ∑ l, ∫ z, ‖bent Δ u q l z‖ ^ 2 ∂(stdGaussian (Ev r)) = ∑ l, q⁻¹ * (∫ z, ‖Δ.push u l z‖ ^ 2 ∂(stdGaussian (Ev r)) - spread (Δ.push u l) q) :=
    Finset.sum_congr rfl fun l _ => h2 l
  have h3 := spread_low Δ hr u hq0'.le hq1.le hq
  have h4 : ((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, ‖Δ.push u l z‖ ^ 2 ∂(stdGaussian (Ev r)) = r * base Δ u := by
    rw [base_eq, mul_inv_cancel_left₀ (by linarith)]
  have h5 : (1 - q) * (r * base Δ u) ≤ (1 - q) * (r * corr Δ u) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (by linarith)) h1q.le
  have h6 : ((r:ℝ) + 1)⁻¹ * (q⁻¹ * (∑ l, ∫ z, ‖Δ.push u l z‖ ^ 2 ∂(stdGaussian (Ev r)) - ∑ l, spread (Δ.push u l) q)) =
      q⁻¹ * (r * base Δ u - ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push u l) q) := by rw [← h4]; ring
  rw [h2', ← Finset.mul_sum, Finset.sum_sub_distrib, h6, inv_mul_le_iff₀ hq0']
  obtain ⟨B, hBd⟩ : ∃ B, B = lineBend r * ((1 - q) * Real.sqrt (1 - q)) := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBd]; have := lineBend_nonneg r; positivity
  rw [mul_assoc 2, ← hBd]
  rw [← hBd] at h3
  have a1 : 1 ≤ q * 2 * r := by nlinarith
  have a2 : B ≤ q * 2 * r * B := le_mul_of_one_le_left hB a1
  linarith

/-- The residuals of the smoothed displacement. -/
theorem bent_spread {u q κ : ℝ} (hu : u ≤ 0) (hq0 : 3 / 4 ≤ q) (hq1 : q < 1)
    (hκ : ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push u l) q ≤ (1 - q) * (r * corr Δ u) - κ * ((1 - q) * Real.sqrt (1 - q)))
    (hb : r * (raise Δ 0 * |u|) ≤ κ * Real.sqrt (1 - q)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ((r:ℝ) + 1)⁻¹ * ∑ l, spread (bent Δ u q l) s ≤ base Δ u * r * (1 - s) := by
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hq0' : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have h2 : ∑ l, spread (bent Δ u q l) s ≤ ∑ l, (1 - s) * (spread (Δ.push u l) q / (1 - q)) :=
    Finset.sum_le_sum fun l _ => mild_spread (push_short Δ u l) hq0' hq1 h0 h1
  rw [← Finset.mul_sum, ← Finset.sum_div] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  refine h3.trans ?_
  have h4 : ((r:ℝ) + 1)⁻¹ * ((1 - s) * ((∑ l, spread (Δ.push u l) q) / (1 - q))) = (((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push u l) q) / (1 - q) * (1 - s) := by ring
  rw [h4]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr h1)
  rw [div_le_iff₀ h1q]
  have h6 : corr Δ u = base Δ u + |u| * raise Δ u := by rw [base_corr, abs_of_nonpos hu]; ring
  have h7 : r * (|u| * raise Δ u) ≤ κ * Real.sqrt (1 - q) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hr0) hb
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (raise_up Δ hu) (abs_nonneg _)
  have h8 := mul_le_mul_of_nonneg_left h7 h1q.le
  rw [h6] at hκ
  linarith

section Path
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow (line r) (coin r) μ)

theorem bent_meas (u q : ℝ) : Measurable fun p : Ev (r + 1) × Ev r => bent Δ u q (lab p.1) p.2 :=
  label_meas (f := bent Δ u q) fun l => (bent_tame Δ u q l).1.measurable

theorem bent_told (u q : ℝ) : Measurable[Y.F 1] fun ω => bent Δ u q (lab (Y.mark ω)) (Y.B 1 ω) := by
  have h1 : Measurable[Y.F 1] fun ω => (Y.mark ω, Y.B 1 ω) := (Y.mark_meas.mono (Y.F.mono zero_le_one) le_rfl).prodMk (Y.adapted 1 zero_le_one le_rfl)
  have e : (fun ω => bent Δ u q (lab (Y.mark ω)) (Y.B 1 ω)) = (fun p : Ev (r + 1) × Ev r => bent Δ u q (lab p.1) p.2) ∘ fun ω => (Y.mark ω, Y.B 1 ω) := rfl
  rw [e]
  exact (bent_meas Δ u q).comp h1

theorem bent_meets (u : ℝ) {q : ℝ} (hq : 0 < q) : Meets Y Δ (u / Real.sqrt q) fun ω => bent Δ u q (lab (Y.mark ω)) (Y.B 1 ω) :=
  ⟨bent_told Δ Y u q, line_L Y fun l => bent_tame Δ u q l, Eventually.of_forall fun _ => bent_mem Δ u hq _ _⟩

theorem bent_cost (P : Price r) (hr : 0 < r) {u q κ : ℝ} (hu : u ≤ 0) (hq0 : 3 / 4 ≤ q) (hq1 : q < 1) (hq : r * (1 - q) ≤ 1 / 2)
    (hκ : ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push u l) q ≤ (1 - q) * (r * corr Δ u) - κ * ((1 - q) * Real.sqrt (1 - q)))
    (hb : r * (raise Δ 0 * |u|) ≤ κ * Real.sqrt (1 - q)) :
    Y.cost P (fun ω => bent Δ u q (lab (Y.mark ω)) (Y.B 1 ω)) ≤ (base Δ u + 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q))) * budget (line r) P := by
  have hB : 0 ≤ 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q)) := by
    have := lineBend_nonneg r
    have := sub_pos.mpr hq1
    positivity
  have h1 := bent_mean Δ hr hu hq0 hq1 hq
  have h2 (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) := bent_spread Δ hu hq0 hq1 hκ hb h0 h1
  have hb0 := base_pos Δ hr u
  obtain ⟨b, hbd⟩ : ∃ b, b = base Δ u + 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q)) := ⟨_, rfl⟩
  have hle : base Δ u ≤ b := by linarith
  rw [← hbd] at h1 ⊢
  exact line_cost Y P (fun l => bent_tame Δ u q l) Δ (bent_even Δ u q) hr (hb0.le.trans hle) h1 fun s h0 h1 =>
    (h2 s h0 h1).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg r)) (sub_nonneg.mpr h1))
end Path

variable (hr : 0 < r) (Z : Paths r)

/-- **The bound from the smoothed displacement.** -/
theorem res_le_bent {u q κ : ℝ} (hu : u ≤ 0) (hq0 : 3 / 4 ≤ q) (hq1 : q < 1) (hq : r * (1 - q) ≤ 1 / 2)
    (hκ : ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push u l) q ≤ (1 - q) * (r * corr Δ u) - κ * ((1 - q) * Real.sqrt (1 - q)))
    (hb : r * (raise Δ 0 * |u|) ≤ κ * Real.sqrt (1 - q)) :
    deltaRes Δ hr Z (u / Real.sqrt q) ≤ base Δ u + 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q)) := by
  have hq0' : 0 < q := by linarith
  have hB : 0 ≤ 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q)) := by
    have := lineBend_nonneg r
    have := sub_pos.mpr hq1
    positivity
  have hb0 : 0 ≤ base Δ u + 2 * lineBend r * ((1 - q) * Real.sqrt (1 - q)) := add_nonneg (base_pos Δ hr u).le hB
  exact res_le_of_line Δ hr Z hb0 _ fun P => ⟨bent_meets Δ Z.main u hq0', bent_cost Δ Z.main P hr hu hq0 hq1 hq hκ hb⟩

/-- **Theorem 1, the cubic upper bound** for the restricted threshold. -/
theorem res_cubic : ∃ C > 0, ∃ t₀ > 0, ∀ t, -t₀ ≤ t → t < 0 → deltaRes Δ hr Z t ≤ base Δ t + C * |t| ^ 3 := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨κ, hκ, hhigh⟩ := spread_high Δ hr
  have hR := raise_pos Δ hr 0
  have hlen : 0 ≤ len r := integral_nonneg fun _ => norm_nonneg _
  have hK := lineBend_nonneg r
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℝ, 1 ≤ M ∧ r * raise Δ 0 ≤ κ * M := by
    refine ⟨max 1 (r * raise Δ 0 / κ), le_max_left _ _, ?_⟩
    have := mul_le_mul_of_nonneg_left (le_max_right 1 (r * raise Δ 0 / κ)) hκ.le
    rwa [mul_div_cancel₀ _ hκ.ne'] at this
  refine ⟨(2 * len r + 3) * M ^ 2 + 2 * lineBend r * M ^ 3, by positivity, (2 * r * M)⁻¹, by positivity, fun t h1 h2 => ?_⟩
  have hta : |t| ≤ (2 * r * M)⁻¹ := by rw [abs_of_neg h2]; linarith
  have hta0 : 0 < |t| := abs_pos.mpr h2.ne
  obtain ⟨ε, hεd⟩ : ∃ ε, ε = M * |t| := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεd]; positivity
  have hrε : r * ε ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hta (by positivity : 0 ≤ r * M)
    rw [hεd]
    calc r * (M * |t|) = r * M * |t| := by ring
      _ ≤ _ := this
      _ = 1 / 2 := by field_simp
  have hε1 : ε ≤ 1 / 2 := by nlinarith
  have hεt : |t| ≤ ε := by rw [hεd]; exact le_mul_of_one_le_left hta0.le hM1
  obtain ⟨q, hqd⟩ : ∃ q, q = 1 - ε ^ 2 := ⟨_, rfl⟩
  have h1q : 1 - q = ε ^ 2 := by rw [hqd]; ring
  have hq0 : 3 / 4 ≤ q := by rw [hqd]; nlinarith
  have hq1 : q < 1 := by rw [hqd]; nlinarith
  have hsε : Real.sqrt (1 - q) = ε := by rw [h1q, Real.sqrt_sq hε0.le]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  have hsq1 : Real.sqrt q ≤ 1 := Real.sqrt_le_one.mpr hq1.le
  have hsq2 : q ≤ Real.sqrt q := by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ q)]
  have hut : |Real.sqrt q * t| ≤ |t| := by rw [abs_mul, abs_of_pos hsq]; exact mul_le_of_le_one_left hta0.le hsq1
  have h3 := res_le_bent Δ hr Z (u := Real.sqrt q * t) (q := q) (κ := κ) (mul_nonpos_of_nonneg_of_nonpos hsq.le h2.le) hq0 hq1
    (by rw [h1q]; nlinarith) (hhigh _ _ (by linarith) (by linarith) hq1) (by
      rw [hsε, hεd]
      calc r * (raise Δ 0 * |Real.sqrt q * t|) ≤ r * (raise Δ 0 * |t|) := by gcongr
        _ = r * raise Δ 0 * |t| := by ring
        _ ≤ κ * M * |t| := mul_le_mul_of_nonneg_right hM2 hta0.le
        _ = _ := by ring)
  rw [mul_div_cancel_left₀ _ hsq.ne', hsε, h1q] at h3
  have h4 : |Real.sqrt q * t - t| ≤ ε ^ 2 * |t| := by
    have : Real.sqrt q * t - t = -((1 - Real.sqrt q) * t) := by ring
    rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right (by linarith) hta0.le
  have h5 : ε ^ 2 * |t| ≤ 1 := by nlinarith
  have h6 := base_move Δ hr (t := t) (u := Real.sqrt q * t) (by linarith) (h4.trans h5)
  have h7 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * len r + 3)
  calc _ ≤ _ := h3
    _ ≤ base Δ t + (2 * len r + 3) * (ε ^ 2 * |t|) + 2 * lineBend r * (ε ^ 2 * ε) := by linarith
    _ = _ := by rw [hεd]; ring
end Multi
#print axioms Multi.res_cubic
