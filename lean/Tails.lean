import Reopt
import Pursuit.GaussJensen
/-! Gaussian tails, and the upper bound for the restricted threshold at large negative margins. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law

/-- The standard normal density. -/
def phi (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- The standard normal tail. -/
def tail (a : ℝ) : ℝ := (gaussianReal 0 1).real (Ioi a)

theorem phi_eq (x : ℝ) : phi x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := by
  rw [phi, gaussianPDFReal]; simp [neg_div]

theorem phi_pos (x : ℝ) : 0 < phi x := gaussianPDFReal_pos 0 1 x one_ne_zero

theorem phi_deriv (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / 2)) (-x) x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).neg
    convert! this using 1; simp
  have h2 := (h1.exp).const_mul (Real.sqrt (2 * Real.pi))⁻¹
  have e : phi = fun x => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2)) := funext phi_eq
  rw [e]
  convert! h2 using 1; ring

theorem tail_nonneg (a : ℝ) : 0 ≤ tail a := measureReal_nonneg

theorem set_gauss (a : ℝ) (f : ℝ → ℝ) : ∫ x in Ioi a, f x ∂(gaussianReal 0 1) = ∫ x in Ioi a, phi x * f x := by
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases h : x ∈ Ioi a <;> simp [h, phi]

theorem gauss_iff (f : ℝ → ℝ) : Integrable f (gaussianReal 0 1) ↔ Integrable fun x => phi x * f x := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  have h : gaussianPDF 0 1 = fun x => ((gaussianPDFReal 0 1 x).toNNReal : ℝ≥0∞) := rfl
  rw [h, integrable_withDensity_iff_integrable_smul (measurable_gaussianPDFReal 0 1).real_toNNReal]
  refine iff_of_eq (congrArg (fun g => Integrable g volume) (funext fun x => ?_))
  rw [NNReal.smul_def, Real.coe_toNNReal _ (gaussianPDFReal_nonneg 0 1 x), smul_eq_mul]; rfl

theorem power_int (a : ℝ) (n : ℕ) : Integrable (fun x : ℝ => (x - a) ^ n) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h : MemLp (fun x : ℝ => x - a) n (gaussianReal 0 1) := (memLp_id_gaussianReal n).sub (memLp_const a)
  refine (h.integrable_norm_pow (Nat.pos_iff_ne_zero.mp hn)).mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_pow]

theorem power_int' (a : ℝ) (n : ℕ) : Integrable (fun x : ℝ => (x - a) ^ n * x) (gaussianReal 0 1) := by
  have h := (power_int a (n + 1)).add ((power_int a n).const_mul a)
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply]; ring

/-- Integration by parts on a half line. -/
theorem parts (a : ℝ) (n : ℕ) : ∫ x in Ioi a, (x - a) ^ (n + 1) * x ∂(gaussianReal 0 1) = (n + 1) * ∫ x in Ioi a, (x - a) ^ n ∂(gaussianReal 0 1) := by
  let F (x : ℝ) : ℝ := (x - a) ^ (n + 1) * phi x
  let F' (x : ℝ) : ℝ := (n + 1) * (phi x * (x - a) ^ n) - phi x * ((x - a) ^ (n + 1) * x)
  have hd (x : ℝ) : HasDerivAt F (F' x) x := by
    have h := (((hasDerivAt_id x).sub_const a).pow (n + 1)).mul (phi_deriv x)
    convert! h using 1
    simp only [F', id, Pi.pow_apply]; push_cast; simp; ring
  have i1 := (gauss_iff _).mp (power_int a n)
  have i2 := (gauss_iff _).mp (power_int' a (n + 1))
  have i3 : Integrable F := ((gauss_iff _).mp (power_int a (n + 1))).congr (Eventually.of_forall fun x => mul_comm _ _)
  have i4 : Integrable F' := (i1.const_mul _).sub i2
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a) (fun x _ => hd x) i4.integrableOn i3.integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (fun x _ => hd x) i4.integrableOn ht
  have hF : F a = 0 := by simp [F]
  have hs := integral_sub (i1.const_mul ((n:ℝ) + 1)).integrableOn (i2.integrableOn (s := Ioi a))
  rw [hF, sub_zero] at h
  rw [set_gauss, set_gauss, ← integral_const_mul]
  linarith

/-- The mean excess over a level. -/
def excess (a : ℝ) : ℝ := ∫ x in Ioi a, (x - a) ∂(gaussianReal 0 1)

theorem excess_nonneg (a : ℝ) : 0 ≤ excess a := setIntegral_nonneg measurableSet_Ioi fun x hx => by have : a < x := hx; linarith

/-- The mean product of the excess and the variable is the tail. -/
theorem excess_tail (a : ℝ) : ∫ x in Ioi a, (x - a) * x ∂(gaussianReal 0 1) = tail a := by
  have h := parts a 0
  simp only [zero_add, pow_one, pow_zero, Nat.cast_zero, one_mul, integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ] at h
  exact h

/-- The tail is at most of the order of the level times the mean excess. -/
theorem tail_le_excess {a : ℝ} (ha : 1 ≤ a) : tail a ≤ 3 * a * excess a := by
  have h1 := excess_tail a
  have h2 := parts a 1
  have i1 := (power_int a 1).integrableOn (s := Ioi a)
  have i2 := (power_int a 2).integrableOn (s := Ioi a)
  have i3 := (power_int a 3).integrableOn (s := Ioi a)
  simp only [pow_one] at i1
  have e1 : ∫ x in Ioi a, (x - a) * x ∂(gaussianReal 0 1) = ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) + a * excess a := by
    rw [excess, ← integral_const_mul, ← integral_add i2 (i1.const_mul a)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x in Ioi a, (x - a) ^ (1 + 1) * x ∂(gaussianReal 0 1) = ∫ x in Ioi a, (x - a) ^ 3 ∂(gaussianReal 0 1) + a * ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) := by
    rw [← integral_const_mul, ← integral_add i3 (i2.const_mul a)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have h3 : 0 ≤ ∫ x in Ioi a, (x - a) ^ 3 ∂(gaussianReal 0 1) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx => pow_nonneg (by have : a < x := hx; linarith) 3
  have h4 : 0 ≤ ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) := setIntegral_nonneg measurableSet_Ioi fun x _ => sq_nonneg _
  rw [e2] at h2
  simp only [pow_one, Nat.cast_one] at h2
  have h5 : a * ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) ≤ 2 * excess a := by rw [excess]; linarith
  have h6 : ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) ≤ a * ∫ x in Ioi a, (x - a) ^ 2 ∂(gaussianReal 0 1) := le_mul_of_one_le_left h4 ha
  have h7 : excess a ≤ a * excess a := le_mul_of_one_le_left (excess_nonneg a) ha
  rw [← h1, e1]; linarith

theorem tail_eq (a : ℝ) : tail a = ∫ x in Ioi a, phi x := by
  have h := set_gauss a fun _ => 1
  simpa [tail] using h

/-- Tails at two levels. -/
theorem tail_shift {a b : ℝ} (hab : a ≤ b) : tail b ≤ tail a * Real.exp (-((b ^ 2 - a ^ 2) / 2)) := by
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have h1 : ∫ x in Ioi b, phi x = ∫ x in Ioi a, phi (x + (b - a)) := by
    have h2 := integral_indicator (μ := volume) (f := phi) (measurableSet_Ioi (a := b))
    have h3 := integral_indicator (μ := volume) (f := fun x => phi (x + (b - a))) (measurableSet_Ioi (a := a))
    rw [← h2, ← h3, ← integral_add_right_eq_self _ (b - a)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h4 : x + (b - a) ∈ Ioi b ↔ x ∈ Ioi a := by simp only [mem_Ioi]; constructor <;> intro h <;> linarith
    by_cases h5 : x ∈ Ioi a
    · simp only [indicator_of_mem h5, indicator_of_mem (h4.mpr h5)]
    · simp only [indicator_of_notMem h5, indicator_of_notMem (fun h => h5 (h4.mp h))]
  rw [tail_eq, tail_eq, h1, ← integral_mul_const]
  refine setIntegral_mono_on (hi.comp_add_right (b - a)).integrableOn (hi.mul_const _).integrableOn measurableSet_Ioi fun x hx => ?_
  have hx : a < x := hx
  rw [phi_eq, phi_eq, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hx.le)]

/-- The tail is at most of the order of the density over the level. -/
theorem tail_le_phi {a : ℝ} (ha : 0 < a) : tail a ≤ phi a / a := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (f := phi) (f' := fun x => -(x * phi x)) (m := 0) (fun x _ => phi_deriv x)
  have i1 : Integrable fun x => x * phi x := ((gauss_iff _).mp (by simpa using power_int 0 1)).congr (Eventually.of_forall fun x => mul_comm _ _)
  have hi : Integrable phi := integrable_gaussianPDFReal 0 1
  have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a) (fun x _ => phi_deriv x) i1.neg.integrableOn hi.integrableOn
  have h2 := h i1.neg.integrableOn ht
  rw [integral_neg, zero_sub, neg_inj] at h2
  rw [le_div_iff₀ ha, ← h2, tail_eq, mul_comm, ← integral_const_mul]
  refine setIntegral_mono_on (hi.const_mul a).integrableOn i1.integrableOn measurableSet_Ioi fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (le_of_lt hx) (phi_pos x).le

/-- The density is at most of the order of the level times the tail. -/
theorem phi_le_tail {a : ℝ} (ha : 1 ≤ a) : phi a ≤ 2 * a * tail a := by
  have h1 := excess_tail a
  have i1 := (power_int a 1).integrableOn (s := Ioi a)
  simp only [pow_one] at i1
  have i0 : Integrable (fun _ : ℝ => a) ((gaussianReal 0 1).restrict (Ioi a)) := integrable_const _
  have e : phi a = excess a + a * tail a := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := a) (f := phi) (f' := fun x => -(x * phi x)) (m := 0) (fun x _ => phi_deriv x)
    have i1' : Integrable fun x => x * phi x := ((gauss_iff _).mp (by simpa using power_int 0 1)).congr (Eventually.of_forall fun x => mul_comm _ _)
    have hi : Integrable phi := integrable_gaussianPDFReal 0 1
    have ht := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := a) (fun x _ => phi_deriv x) i1'.neg.integrableOn hi.integrableOn
    have h2 := h i1'.neg.integrableOn ht
    rw [integral_neg, zero_sub, neg_inj] at h2
    have h3 := set_gauss a fun x => x
    have h4 : ∫ x in Ioi a, x ∂(gaussianReal 0 1) = excess a + a * tail a := by
      have h5 : a * tail a = ∫ _ in Ioi a, a ∂(gaussianReal 0 1) := by simp [tail, mul_comm]
      rw [h5, excess, ← integral_add i1 i0]
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    rw [← h2, ← h4, h3]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  have h2 : a * excess a ≤ tail a := by
    rw [← h1, excess, ← integral_const_mul]
    refine setIntegral_mono_on (i1.const_mul a) ?_ measurableSet_Ioi fun x hx => ?_
    · have := (power_int' a 1).integrableOn (s := Ioi a); simpa using this
    · have hx : a < x := hx; nlinarith
  have h3 : excess a ≤ a * excess a := le_mul_of_one_le_left (excess_nonneg a) ha
  have h4 : tail a ≤ a * tail a := le_mul_of_one_le_left (tail_nonneg a) ha
  linarith

section Faces
variable {r : ℕ} (Δ : Simplex r)

/-- The law of the score along a unit vector. -/
theorem score_law {u : Ev r} (hu : ‖u‖ = 1) : (stdGaussian (Ev r)).map (fun z => ⟪u, z⟫) = gaussianReal 0 1 := by
  have h := map_dual_stdGaussian (innerSL ℝ u)
  rw [innerSL_apply_norm, hu] at h
  simpa using h

/-- The unit normal of a facet, pointing outwards. -/
def face (l j : Fin (r + 1)) : Ev r := -((Real.sqrt 2)⁻¹ • Δ.dir l j)

theorem face_norm {l j : Fin (r + 1)} (hj : j ≠ l) : ‖face Δ l j‖ = 1 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [face, norm_neg, norm_smul, Δ.dir_norm hj, norm_inv, Real.norm_eq_abs, abs_of_pos h2, inv_mul_cancel₀ h2.ne']

theorem face_dir (l j : Fin (r + 1)) (z : Ev r) : ⟪z, Δ.dir l j⟫ = -(Real.sqrt 2 * ⟪face Δ l j, z⟫) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  rw [face, inner_neg_left, real_inner_smul_left, real_inner_comm]; field_simp

theorem face_gap (a : ℝ) (l j : Fin (r + 1)) (z : Ev r) : Δ.gap (-(Real.sqrt 2 * a)) l z j = Real.sqrt 2 * (⟪face Δ l j, z⟫ - a) := by
  rw [Simplex.gap, face_dir]; ring

/-- The correlation of the displacement with the vector, by the violated scores. -/
theorem push_corr_face {a : ℝ} (ha : 0 ≤ a) (l : Fin (r + 1)) (z : Ev r) : -⟪Δ.push (-(Real.sqrt 2 * a)) l z, z⟫ ≤
    ∑ j ∈ Finset.univ.erase l, (Ioi a).indicator (fun x => (x - a) * x) ⟪face Δ l j, z⟫ := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  rw [Simplex.push, sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [real_inner_smul_left, real_inner_comm, face_dir, mul_neg, neg_neg]
  set x := ⟪face Δ l j, z⟫
  have h3 := Δ.lift_nonneg (t := -(Real.sqrt 2 * a)) (l := l) z
  have h0 := Δ.mul_nonneg (t := -(Real.sqrt 2 * a)) (l := l) z j
  have h4 : 2 * Δ.mul (-(Real.sqrt 2 * a)) l z j ≤ max (Real.sqrt 2 * (x - a)) 0 := by
    have h5 : Δ.mul (-(Real.sqrt 2 * a)) l z j ≤ Δ.lift (-(Real.sqrt 2 * a)) l z := by
      rw [← Δ.mul_sum]; exact Finset.single_le_sum (fun i _ => Δ.mul_nonneg z i) hj
    rcases h0.eq_or_lt with h6 | h6
    · rw [← h6, mul_zero]; exact le_max_right _ _
    · have h7 : Δ.mul (-(Real.sqrt 2 * a)) l z j = Δ.wall (-(Real.sqrt 2 * a)) l z j := by
        rcases max_choice (Δ.wall (-(Real.sqrt 2 * a)) l z j) 0 with h8 | h8
        · exact h8
        · rw [Simplex.mul, h8] at h6; exact absurd h6 (lt_irrefl _)
      refine le_trans ?_ (le_max_left _ _)
      rw [Simplex.wall, face_gap] at h7
      linarith
  by_cases hx : a < x
  · rw [indicator_of_mem (show x ∈ Ioi a from hx)]
    rw [max_eq_left (by have := sub_pos.mpr hx; positivity)] at h4
    have hx0 : 0 ≤ x := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg h2.le hx0)
    have h6 : Real.sqrt 2 * (x - a) * (Real.sqrt 2 * x) = 2 * ((x - a) * x) := by
      linear_combination (x - a) * x * hs
    linarith
  · rw [indicator_of_notMem (show x ∉ Ioi a from hx)]
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith))] at h4
    rw [le_antisymm (by linarith) h0, zero_mul]

/-- **The correlation is at most the probability of one violation.** -/
theorem corr_le_tail (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) : corr Δ (-(Real.sqrt 2 * a)) ≤ tail a := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hm : Measurable fun x : ℝ => (Ioi a).indicator (fun x => (x - a) * x) x := (by fun_prop : Measurable fun x : ℝ => (x - a) * x).indicator measurableSet_Ioi
  have hi : Integrable (fun x : ℝ => (Ioi a).indicator (fun x => (x - a) * x) x) (gaussianReal 0 1) := by
    have := power_int' a 1
    simp only [pow_one] at this
    exact this.indicator measurableSet_Ioi
  have h1 {l j : Fin (r + 1)} (hj : j ≠ l) : Integrable (fun z => (Ioi a).indicator (fun x => (x - a) * x) ⟪face Δ l j, z⟫) (stdGaussian (Ev r)) ∧
      ∫ z, (Ioi a).indicator (fun x => (x - a) * x) ⟪face Δ l j, z⟫ ∂(stdGaussian (Ev r)) = tail a := by
    have hL := score_law (face_norm Δ hj)
    have hc : Measurable fun z : Ev r => ⟪face Δ l j, z⟫ := by fun_prop
    rw [← hL] at hi
    refine ⟨hi.comp_measurable hc, ?_⟩
    rw [← excess_tail, ← integral_indicator measurableSet_Ioi, ← hL, integral_map hc.aemeasurable hm.aestronglyMeasurable]
  have h2 (l : Fin (r + 1)) : -∫ z, ⟪Δ.push (-(Real.sqrt 2 * a)) l z, z⟫ ∂(stdGaussian (Ev r)) ≤ r * tail a := by
    rw [← integral_neg]
    have i1 (j) (hj : j ∈ Finset.univ.erase l) := (h1 (Finset.ne_of_mem_erase hj)).1
    refine (integral_mono (push_corr_int Δ _ l).neg (integrable_finsetSum _ i1) (push_corr_face Δ ha l)).trans (le_of_eq ?_)
    rw [integral_finsetSum _ i1, Finset.sum_congr rfl fun j hj => (h1 (Finset.ne_of_mem_erase hj)).2, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]
  have h3 := mean_le h2
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (r:ℝ)⁻¹)
  rw [corr]
  refine h4.trans (le_of_eq ?_)
  rw [inv_mul_cancel_left₀ hr'.ne']

/-- **Theorem 2, restricted threshold, from above.** -/
theorem res_le_tail (hr : 0 < r) (Z : Paths r) {a : ℝ} (ha : 0 ≤ a) : deltaRes Δ hr Z (-(Real.sqrt 2 * a)) ≤ tail a := by
  have ht : -(Real.sqrt 2 * a) ≤ 0 := neg_nonpos.mpr (by positivity)
  refine (res_le_max Δ hr Z _).trans (max_le ?_ (corr_le_tail Δ hr ha))
  refine le_trans ?_ (corr_le_tail Δ hr ha)
  rw [base_corr]
  linarith [mul_nonpos_of_nonpos_of_nonneg ht (raise_nonneg Δ (-(Real.sqrt 2 * a)))]
end Faces
end Multi
#print axioms Multi.res_le_tail
#print axioms Multi.phi_le_tail
#print axioms Multi.tail_shift
