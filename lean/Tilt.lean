import Twin
import Gain
/-! Weights on a set of high probability. The indicator of the complement of a rare set is changed on the unit ball,
so that its first moments vanish. The change is smaller than the square root of the probability of the rare set. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- The indicator of the unit ball. -/
def hub (y : Ev r) : ℝ := (Metric.ball (0 : Ev r) 1).indicator (fun _ => 1) y

theorem hub_meas : Measurable (hub (r := r)) := measurable_const.indicator Metric.isOpen_ball.measurableSet
theorem hub_mem (y : Ev r) : 0 ≤ hub y ∧ hub y ≤ 1 := by
  by_cases h : y ∈ Metric.ball (0 : Ev r) 1 <;> simp [hub, h]
theorem hub_in {y : Ev r} (h : ‖y‖ < 1) : hub y = 1 := by rw [hub, indicator_of_mem]; simpa using h
theorem hub_out {y : Ev r} (h : 1 ≤ ‖y‖) : hub y = 0 := by rw [hub, indicator_of_notMem]; simpa using h
theorem hub_norm {x y : Ev r} (h : ‖x‖ = ‖y‖) : hub x = hub y := by
  rcases lt_or_ge ‖x‖ 1 with h1 | h1
  · rw [hub_in h1, hub_in (h ▸ h1)]
  · rw [hub_out h1, hub_out (h ▸ h1)]

theorem hub_bdd (u : Ev r) : Bdd fun y => ⟪u, y⟫ * hub y := by
  refine ⟨(by fun_prop : Measurable fun y : Ev r => ⟪u, y⟫).mul hub_meas, ‖u‖, fun y => ?_⟩
  show |⟪u, y⟫ * hub y| ≤ ‖u‖
  rcases lt_or_ge ‖y‖ 1 with h | h
  · rw [hub_in h, mul_one]
    exact (abs_real_inner_le_norm u y).trans (mul_le_of_le_one_right (norm_nonneg _) h.le)
  · rw [hub_out h, mul_zero, abs_zero]; exact norm_nonneg _

theorem hub_mean (u : Ev r) : ∫ y, ⟪u, y⟫ * hub y ∂(stdGaussian (Ev r)) = 0 := by
  have h := stdGaussian_map (LinearIsometryEquiv.neg ℝ (E := Ev r))
  have h1 : ∫ y, ⟪u, y⟫ * hub y ∂(stdGaussian (Ev r)) = ∫ y, ⟪u, -y⟫ * hub (-y) ∂(stdGaussian (Ev r)) := by
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (hub_bdd u).1.aestronglyMeasurable]; rfl
  have h2 : (fun y : Ev r => ⟪u, -y⟫ * hub (-y)) = fun y => -(⟪u, y⟫ * hub y) := by
    funext y; rw [inner_neg_right, hub_norm (norm_neg y)]; ring
  rw [h2, integral_neg] at h1
  linarith

/-- The second moments on the ball are a multiple of the inner product. -/
theorem hub_second (hr : 0 < r) : ∃ β : ℝ, 0 < β ∧ ∀ u w : Ev r, ∫ y, ⟪u, y⟫ * (⟪w, y⟫ * hub y) ∂(stdGaussian (Ev r)) = β * ⟪u, w⟫ := by
  set γ := stdGaussian (Ev r)
  let Q (u : Ev r) : ℝ := ∫ y, ⟪u, y⟫ ^ 2 * hub y ∂γ
  have hb (u w : Ev r) : Bdd fun y => ⟪u, y⟫ * (⟪w, y⟫ * hub y) := by
    have e : (fun y : Ev r => ⟪u, y⟫ * (⟪w, y⟫ * hub y)) = fun y => (⟪u, y⟫ * hub y) * (⟪w, y⟫ * hub y) := by
      funext y
      rcases lt_or_ge ‖y‖ 1 with h | h
      · rw [hub_in h]; ring
      · rw [hub_out h]; ring
    rw [e]; exact (hub_bdd u).mul (hub_bdd w)
  have hq (u : Ev r) : Integrable (fun y => ⟪u, y⟫ ^ 2 * hub y) γ := (hb u u).int.congr (Eventually.of_forall fun y => by simp only; ring)
  have hrot {u w : Ev r} (h : ‖u‖ = ‖w‖) : Q u = Q w := by
    let R := (ℝ ∙ (u - w))ᗮ.reflection
    have hR : R u = w := Submodule.reflection_sub h
    have h1 := stdGaussian_map R
    show ∫ y, ⟪u, y⟫ ^ 2 * hub y ∂γ = ∫ y, ⟪w, y⟫ ^ 2 * hub y ∂γ
    conv_rhs => rw [show γ = _ from h1.symm]
    have hm : Measurable fun y : Ev r => ⟪w, y⟫ ^ 2 * hub y := (by fun_prop : Measurable fun y : Ev r => ⟪w, y⟫ ^ 2).mul hub_meas
    rw [integral_map (by fun_prop) hm.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [← hR, R.inner_map_map, hub_norm (R.norm_map y)]
  let e : Ev r := EuclideanSpace.single ⟨0, hr⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hs (c : ℝ) (u : Ev r) : Q (c • u) = c ^ 2 * Q u := by
    show ∫ y, ⟪c • u, y⟫ ^ 2 * hub y ∂γ = c ^ 2 * ∫ y, ⟪u, y⟫ ^ 2 * hub y ∂γ
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; rw [real_inner_smul_left]; ring
  have hQ (u : Ev r) : Q u = Q e * ‖u‖ ^ 2 := by
    rw [hrot (w := ‖u‖ • e) (by rw [norm_smul, he, norm_norm, mul_one]), hs]; ring
  refine ⟨Q e, ?_, fun u w => ?_⟩
  · have h1 : ∀ y ∈ Metric.ball ((1 / 2 : ℝ) • e) (1 / 4), 1 / 16 ≤ ⟪e, y⟫ ^ 2 * hub y := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h2 : y = (1 / 2 : ℝ) • e + (y - (1 / 2 : ℝ) • e) := by abel
      have h3 : ‖y‖ < 1 := by
        rw [h2]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, he]; norm_num; linarith
      have h4 : 1 / 4 ≤ ⟪e, y⟫ := by
        have h5 := abs_le.mp (abs_real_inner_le_norm e (y - (1 / 2 : ℝ) • e))
        rw [he, one_mul] at h5
        rw [h2, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
        linarith [h5.1]
      rw [hub_in h3]; nlinarith
    have h6 := ball_pos ((1 / 2 : ℝ) • e) (ε := 1 / 4) (by norm_num)
    have h7 : 1 / 16 * γ.real (Metric.ball ((1 / 2 : ℝ) • e) (1 / 4)) ≤ Q e := by
      rw [← integral_indicator_one Metric.isOpen_ball.measurableSet, ← integral_const_mul]
      refine integral_mono (((integrable_const (1:ℝ)).indicator Metric.isOpen_ball.measurableSet).const_mul _) (hq e) fun y => ?_
      by_cases hy : y ∈ Metric.ball ((1 / 2 : ℝ) • e) (1 / 4)
      · simp only [indicator_of_mem hy, Pi.one_apply, mul_one]; exact h1 y hy
      · simp only [indicator_of_notMem hy, mul_zero]; exact mul_nonneg (sq_nonneg _) (hub_mem y).1
    exact lt_of_lt_of_le (by positivity) h7
  · have h1 : ∫ y, ⟪u, y⟫ * (⟪w, y⟫ * hub y) ∂γ = (Q (u + w) - Q (u - w)) / 4 := by
      show _ = (∫ y, ⟪u + w, y⟫ ^ 2 * hub y ∂γ - ∫ y, ⟪u - w, y⟫ ^ 2 * hub y ∂γ) / 4
      rw [← integral_sub (hq _) (hq _), ← integral_div]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only; rw [inner_add_left, inner_sub_left]; ring
    rw [h1, hQ (u + w), hQ (u - w), norm_add_sq_real, norm_sub_sq_real]; ring

theorem split_power {x q : ℝ} (hx : 0 ≤ x) (hq : 0 < q) : x ≤ q ^ 3 * x ^ 4 + q⁻¹ := by
  rcases le_total x q⁻¹ with h | h
  · nlinarith [mul_nonneg (pow_nonneg hq.le 3) (pow_nonneg hx 4)]
  · have h1 : 1 ≤ q * x := by rwa [inv_le_iff_one_le_mul₀' hq] at h
    have h2 : 1 ≤ (q * x) ^ 3 := one_le_pow₀ h1
    have h3 : q ^ 3 * x ^ 4 = x * (q * x) ^ 3 := by ring
    have := inv_pos.mpr hq
    nlinarith

/-- **Weights without first moments.** -/
theorem weight_exists (hr : 0 < r) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (A : Set (Ev r)) (q : ℝ), MeasurableSet A → Disjoint A (Metric.ball 0 1) → 0 < q →
    (stdGaussian (Ev r)).real A ≤ q ^ 4 → C * q ^ 3 ≤ 1 → ∃ g : Ev r → ℝ, Bdd g ∧ (∀ y, g y ≤ 1) ∧ (∀ y ∈ A, g y = 1) ∧
      ∫ y, g y ∂(stdGaussian (Ev r)) = (stdGaussian (Ev r)).real A ∧ (∀ z, ∫ y, g y * ⟪z, y⟫ ∂(stdGaussian (Ev r)) = 0) ∧
      (∀ y, |g y| ≤ A.indicator (fun _ => 1) y + C * q ^ 3) ∧ ∫ y, |g y| * Real.exp (‖y‖ ^ 2 / 32) ∂(stdGaussian (Ev r)) ≤ C * q ^ 3 := by
  obtain ⟨β, hβ, h2⟩ := hub_second hr
  set γ := stdGaussian (Ev r)
  have i8 := exp_sq_int (r := r) (s := 1 / 8) (by norm_num)
  have i32 := exp_sq_int (r := r) (s := 1 / 32) (by norm_num)
  set Λ := ∫ y : Ev r, Real.exp (1 / 8 * ‖y‖ ^ 2) ∂γ with hΛ
  set M := ∫ y : Ev r, Real.exp (1 / 32 * ‖y‖ ^ 2) ∂γ with hM
  have hΛ0 : 0 ≤ Λ := integral_nonneg fun _ => (Real.exp_pos _).le
  have hM0 : 0 ≤ M := integral_nonneg fun _ => (Real.exp_pos _).le
  set C1 := β⁻¹ * (32 * (Λ + 1)) with hC1
  have hC10 : 0 ≤ C1 := by positivity
  refine ⟨1 + (Λ + 1) + C1 * M + C1, by nlinarith [mul_nonneg hC10 hM0], fun A q hA hd hq hp hC => ?_⟩
  have hq3 : 0 < q ^ 3 := by positivity
  have h1b (y : Ev r) : 0 ≤ A.indicator (fun _ => (1:ℝ)) y ∧ A.indicator (fun _ => (1:ℝ)) y ≤ 1 := by
    by_cases h : y ∈ A <;> simp [h]
  have h1m : Measurable (A.indicator fun _ => (1:ℝ)) := measurable_const.indicator hA
  have hw (y : Ev r) : Real.exp (1 / 32 * ‖y‖ ^ 2) ≤ q ^ 3 * Real.exp (1 / 8 * ‖y‖ ^ 2) + q⁻¹ := by
    refine (split_power (Real.exp_pos _).le hq).trans (le_of_eq ?_)
    rw [← Real.exp_nat_mul]; congr 3; push_cast; ring
  have iA : Integrable (fun y => A.indicator (fun _ => (1:ℝ)) y * Real.exp (1 / 32 * ‖y‖ ^ 2)) γ :=
    i32.bdd_mul (c := 1) h1m.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h1b y).1]; exact (h1b y).2)
  have i1 : Integrable (A.indicator fun _ => (1:ℝ)) γ := (integrable_const _).indicator hA
  have eA : ∫ y, A.indicator (fun _ => (1:ℝ)) y ∂γ = γ.real A := integral_indicator_one hA
  have hJ : ∫ y, A.indicator (fun _ => (1:ℝ)) y * Real.exp (1 / 32 * ‖y‖ ^ 2) ∂γ ≤ (Λ + 1) * q ^ 3 := by
    calc _ ≤ ∫ y, (q ^ 3 * Real.exp (1 / 8 * ‖y‖ ^ 2) + q⁻¹ * A.indicator (fun _ => (1:ℝ)) y) ∂γ := by
          refine integral_mono iA ((i8.const_mul _).add (i1.const_mul _)) fun y => ?_
          simp only
          by_cases h : y ∈ A
          · simp only [indicator_of_mem h, one_mul, mul_one]; exact hw y
          · simp only [indicator_of_notMem h, zero_mul, mul_zero, add_zero]; positivity
      _ = q ^ 3 * Λ + q⁻¹ * γ.real A := by rw [integral_add (i8.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, eA]
      _ ≤ q ^ 3 * Λ + q⁻¹ * q ^ 4 := by gcongr
      _ = _ := by field_simp
  let m : Ev r := ∫ y, A.indicator (fun _ => (1:ℝ)) y • y ∂γ
  have im : Integrable (fun y : Ev r => A.indicator (fun _ => (1:ℝ)) y • y) γ :=
    id_int.bdd_smul 1 h1m.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h1b y).1]; exact (h1b y).2)
  have hm : ‖m‖ ≤ 32 * ((Λ + 1) * q ^ 3) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hJ (by norm_num : (0:ℝ) ≤ 32))
    rw [← integral_const_mul]
    refine integral_mono im.norm (iA.const_mul _) fun y => ?_
    simp only
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h1b y).1, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (h1b y).1
    have := Real.add_one_le_exp (1 / 32 * ‖y‖ ^ 2)
    nlinarith [sq_nonneg (‖y‖ - 1)]
  have hmi (z : Ev r) : ⟪m, z⟫ = ∫ y, A.indicator (fun _ => (1:ℝ)) y * ⟪z, y⟫ ∂γ := by
    rw [real_inner_comm, ← integral_inner im z]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only; rw [real_inner_smul_right]
  have hμ : β⁻¹ * ‖m‖ ≤ C1 * q ^ 3 := by
    rw [hC1, mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_left hm (by positivity)
  have hC2 : C1 * q ^ 3 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC10 hM0]) hq3.le) hC
  let g (y : Ev r) : ℝ := A.indicator (fun _ => 1) y - β⁻¹ * (⟪m, y⟫ * hub y)
  have b1 : Bdd (A.indicator fun _ => (1:ℝ)) := ⟨h1m, 1, fun y => by rw [abs_of_nonneg (h1b y).1]; exact (h1b y).2⟩
  have b2 : Bdd fun y : Ev r => β⁻¹ * (⟪m, y⟫ * hub y) := (Bdd.const β⁻¹).mul (hub_bdd m)
  have hsmall (y : Ev r) : |β⁻¹ * (⟪m, y⟫ * hub y)| ≤ C1 * q ^ 3 := by
    refine le_trans ?_ hμ
    rw [abs_mul, abs_of_pos (inv_pos.mpr hβ)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hβ).le
    rcases lt_or_ge ‖y‖ 1 with h | h
    · rw [hub_in h, mul_one]; exact (abs_real_inner_le_norm m y).trans (mul_le_of_le_one_right (norm_nonneg _) h.le)
    · rw [hub_out h, mul_zero, abs_zero]; exact norm_nonneg _
  have hin (y) (hy : y ∈ A) : g y = 1 := by
    have h5 : 1 ≤ ‖y‖ := by
      by_contra hh
      exact Set.disjoint_left.mp hd hy (by simpa using hh)
    simp only [g, hub_out h5, indicator_of_mem hy, mul_zero, sub_zero]
  have hg : Bdd g := b1.sub b2
  have habs (y) : |g y| ≤ A.indicator (fun _ => 1) y + C1 * q ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (h1b y).1]
    linarith [hsmall y]
  refine ⟨g, hg, fun y => ?_, hin, ?_, fun z => ?_, fun y => (habs y).trans ?_, ?_⟩
  · by_cases hy : y ∈ A
    · exact (hin y hy).le
    · have := (abs_le.mp (hsmall y)).1
      simp only [g, indicator_of_notMem hy]; linarith
  · rw [integral_sub b1.int b2.int, integral_const_mul, hub_mean, eA]; ring
  · have e : (fun y => g y * ⟪z, y⟫) = fun y => A.indicator (fun _ => (1:ℝ)) y * ⟪z, y⟫ - β⁻¹ * (⟪z, y⟫ * (⟪m, y⟫ * hub y)) := by
      funext y; simp only [g]; ring
    have i3 : Integrable (fun y => A.indicator (fun _ => (1:ℝ)) y * ⟪z, y⟫) γ :=
      (id_int.const_inner z).bdd_mul (c := 1) h1m.aestronglyMeasurable (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_of_nonneg (h1b y).1]; exact (h1b y).2)
    have i4 : Integrable (fun y => ⟪z, y⟫ * (⟪m, y⟫ * hub y)) γ :=
      (id_int.const_inner z).mul_bdd (c := ‖m‖) (hub_bdd m).1.aestronglyMeasurable (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]
        rcases lt_or_ge ‖y‖ 1 with h | h
        · rw [hub_in h, mul_one]; exact (abs_real_inner_le_norm m y).trans (mul_le_of_le_one_right (norm_nonneg _) h.le)
        · rw [hub_out h, mul_zero, abs_zero]; exact norm_nonneg _)
    rw [e, integral_sub i3 (i4.const_mul _), integral_const_mul, h2, ← hmi, real_inner_comm]
    field_simp; ring
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC10 hM0]) hq3.le) _
  · have e32 (y : Ev r) : ‖y‖ ^ 2 / 32 = 1 / 32 * ‖y‖ ^ 2 := by ring
    simp only [e32]
    calc _ ≤ ∫ y, (A.indicator (fun _ => (1:ℝ)) y * Real.exp (1 / 32 * ‖y‖ ^ 2) + C1 * q ^ 3 * Real.exp (1 / 32 * ‖y‖ ^ 2)) ∂γ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) (iA.add (i32.const_mul _)) (Eventually.of_forall fun y => ?_)
          simp only
          rw [← add_mul]; exact mul_le_mul_of_nonneg_right (habs y) (Real.exp_pos _).le
      _ ≤ (Λ + 1) * q ^ 3 + C1 * q ^ 3 * M := by
          rw [integral_add iA (i32.const_mul _), integral_const_mul]; linarith
      _ ≤ _ := by nlinarith [mul_nonneg hC10 hq3.le]
end Multi
#print axioms Multi.weight_exists
