import Uniform
import Pursuit.Perturb
import Angle
import Gauss
/-! The Mehler kernel. A Gaussian vector that is shifted and shrunk has a density against the standard
Gaussian law, and for weak correlation it is close to its first-order expansion. A pair of frames with a
small overlap is no more correlated than a pair with scalar correlation. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- The density ratio on the line. -/
def lens (s z y : ℝ) : ℝ := (√(1 - s ^ 2))⁻¹ * Real.exp ((2 * s * (z * y) - s ^ 2 * (z ^ 2 + y ^ 2)) / (2 * (1 - s ^ 2)))

theorem lens_nonneg (s z y : ℝ) : 0 ≤ lens s z y := mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem lens_meas (s z : ℝ) : Measurable (lens s z) := by unfold lens; fun_prop

theorem lens_law {s : ℝ} (h : s ^ 2 < 1) (z : ℝ) :
    gaussianReal (s * z) (1 - s ^ 2).toNNReal = (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (lens s z y) := by
  have hv : 0 < 1 - s ^ 2 := by linarith
  have hv' : (1 - s ^ 2).toNNReal ≠ 0 := by simpa using h
  rw [gaussianReal_of_var_ne_zero _ hv', gaussianReal_of_var_ne_zero _ one_ne_zero, ← withDensity_mul _ (measurable_gaussianPDF 0 1) (lens_meas s z).ennreal_ofReal]
  congr 1
  funext y
  rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  rw [gaussianPDFReal, gaussianPDFReal, lens, Real.coe_toNNReal _ hv.le, NNReal.coe_one, mul_one, sub_zero,
    Real.sqrt_mul (by positivity) (1 - s ^ 2), mul_inv, mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  field_simp; ring

/-- The density ratio in several dimensions. -/
def glass (s : ℝ) (z y : Ev r) : ℝ := (√(1 - s ^ 2))⁻¹ ^ r * Real.exp ((2 * s * ⟪z, y⟫ - s ^ 2 * (‖z‖ ^ 2 + ‖y‖ ^ 2)) / (2 * (1 - s ^ 2)))

theorem glass_nonneg (s : ℝ) (z y : Ev r) : 0 ≤ glass s z y := mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _) (Real.exp_pos _).le

theorem glass_meas (s : ℝ) (z : Ev r) : Measurable (glass s z) := by unfold glass; fun_prop

theorem glass_prod (s : ℝ) (z y : Ev r) : glass s z y = ∏ i, lens s (z i) (y i) := by
  simp only [lens, glass, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 2
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  congr 3
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

/-- A product of laws with densities. -/
theorem pi_dens (μ : Fin r → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] {f : Fin r → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, IsProbabilityMeasure ((μ i).withDensity (f i))] :
    Measure.pi (fun i => (μ i).withDensity (f i)) = (Measure.pi μ).withDensity fun x => ∏ i, f i (x i) := by
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have e : (univ.pi s).indicator (fun x : Fin r → ℝ => ∏ i, f i (x i)) = fun x => ∏ i, (s i).indicator (f i) (x i) := by
    funext x
    by_cases hx : x ∈ univ.pi s
    · rw [indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hx i trivial) _).symm
    · rw [indicator_of_notMem hx]
      obtain ⟨i, hi⟩ : ∃ i, x i ∉ s i := by simpa [Set.mem_pi] using hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  have hi : iIndepFun (fun i (x : Fin r → ℝ) => (s i).indicator (f i) (x i)) (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun i => (s i).indicator (f i)) fun i => ((hf i).indicator (hs i)).aemeasurable)
  rw [e, lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun i => ((hf i).indicator (hs i)).comp (measurable_pi_apply i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i), (measurePreserving_eval μ i).lintegral_comp ((hf i).indicator (hs i))]

theorem glass_law {s : ℝ} (h : s ^ 2 < 1) (z : Ev r) :
    (stdGaussian (Ev r)).map (fun w => s • z + √(1 - s ^ 2) • w) = (stdGaussian (Ev r)).withDensity fun y => ENNReal.ofReal (glass s z y) := by
  have hv : 0 < 1 - s ^ 2 := by linarith
  have h1 (i : Fin r) : (gaussianReal 0 1).map (fun w => s * z i + √(1 - s ^ 2) * w) = gaussianReal (s * z i) (1 - s ^ 2).toNNReal := by
    have := gaussianReal_map_const_add (μ := 0) (v := (1 - s ^ 2).toNNReal) (s * z i)
    rw [zero_add] at this
    have hw : (1 - s ^ 2).toNNReal = (NNReal.mk (√(1 - s ^ 2) ^ 2) (sq_nonneg _)) * 1 := by
      rw [mul_one]; ext; rw [Real.coe_toNNReal _ hv.le, NNReal.coe_mk, Real.sq_sqrt hv.le]
    rw [← this, hw, show gaussianReal 0 (NNReal.mk (√(1 - s ^ 2) ^ 2) (sq_nonneg _) * 1) = (gaussianReal 0 1).map (√(1 - s ^ 2) * ·) by
      rw [gaussianReal_map_const_mul, mul_zero], Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  have h2 := lens_law h
  have (i : Fin r) : IsProbabilityMeasure ((gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (lens s (z i) y)) := by rw [← h2]; infer_instance
  have h3 := pi_dens (fun _ : Fin r => gaussianReal 0 1) (f := fun i y => ENNReal.ofReal (lens s (z i) y)) fun i => (lens_meas s (z i)).ennreal_ofReal
  have hT : Measurable (toLp 2 : (Fin r → ℝ) → Ev r) := by fun_prop
  have h4 : (Measure.pi fun _ : Fin r => gaussianReal 0 1).map (fun x i => s * z i + √(1 - s ^ 2) * x i) =
      Measure.pi fun i => (gaussianReal 0 1).withDensity fun y => ENNReal.ofReal (lens s (z i) y) := by
    have (i : Fin r) : IsProbabilityMeasure ((gaussianReal 0 1).map fun w => s * z i + √(1 - s ^ 2) * w) := by rw [h1]; infer_instance
    have h5 := Measure.pi_map_pi (μ := fun _ : Fin r => gaussianReal 0 1) (f := fun i w => s * z i + √(1 - s ^ 2) * w) fun i => by fun_prop
    rw [h5]; simp_rw [h1, h2]
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) hT]
  have e : (fun w : Ev r => s • z + √(1 - s ^ 2) • w) ∘ toLp 2 = toLp 2 ∘ fun (x : Fin r → ℝ) i => s * z i + √(1 - s ^ 2) * x i := by
    funext x; ext i; simp
  rw [e, ← Measure.map_map hT (by fun_prop), h4, h3]
  ext A hA
  rw [Measure.map_apply hT hA, withDensity_apply _ (hT hA), withDensity_apply _ hA, setLIntegral_map hA (glass_meas s z).ennreal_ofReal hT]
  refine lintegral_congr fun x => ?_
  rw [glass_prod, ENNReal.ofReal_prod_of_nonneg fun i _ => lens_nonneg _ _ _]

/-- **The shifted and shrunk mean as a mean against the density.** -/
theorem glass_int {s : ℝ} (h : s ^ 2 < 1) (z : Ev r) {g : Ev r → ℝ} (hg : Measurable g) :
    ∫ w, g (s • z + √(1 - s ^ 2) • w) ∂(stdGaussian (Ev r)) = ∫ y, glass s z y * g y ∂(stdGaussian (Ev r)) := by
  rw [← integral_map (φ := fun w => s • z + √(1 - s ^ 2) • w) (by fun_prop) hg.aestronglyMeasurable, glass_law h,
    integral_withDensity_eq_integral_toReal_smul (glass_meas s z).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ENNReal.toReal_ofReal (glass_nonneg s z y), smul_eq_mul]

theorem exp_second (x : ℝ) : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := by
  have h0 := Real.add_one_le_exp x
  rw [abs_of_nonneg (by linarith)]
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 1 ≤ Real.exp x := Real.one_le_exp h
    have h4 : Real.exp x * (1 - x) ≤ 1 := by nlinarith [Real.exp_pos x]
    nlinarith
  · rw [abs_of_nonpos h]
    have h1 := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    have h5 : Real.exp x ≤ 1 + x + x ^ 2 := by
      have h6 : Real.exp x * (1 - x) ≤ 1 := by nlinarith [Real.exp_pos x]
      have h7 : 0 < 1 - x := by linarith
      rw [← le_div_iff₀ h7] at h6
      refine h6.trans ?_
      rw [div_le_iff₀ h7]
      nlinarith [pow_nonneg (neg_nonneg.mpr h) 3]
    nlinarith [sq_nonneg x]

theorem pow_sub_one_le_aux (r : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : (1 + q) ^ r - 1 ≤ 2 ^ r * r * q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h2 : (1 + q) ^ r ≤ 2 ^ r := pow_le_pow_left₀ (by linarith) (by linarith) r
    have h3 : (0:ℝ) < 2 ^ r := by positivity
    have h4 : (0:ℝ) ≤ 2 ^ r * r * q := by positivity
    rw [pow_succ, pow_succ]; push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 h0]

set_option maxHeartbeats 1000000 in
/-- The kernel is close to its first-order expansion. -/
theorem glass_near (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 64 → ∀ z y : Ev r,
    |glass s z y - 1 - s * ⟪z, y⟫| ≤ C * s ^ 2 * Real.exp ((‖z‖ ^ 2 + ‖y‖ ^ 2) / 32) := by
  refine ⟨2 ^ r * r + 128 ^ 2 + 128, by positivity, fun s h0 h1 z y => ?_⟩
  set N := ‖z‖ ^ 2 + ‖y‖ ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have hs2 : s ^ 2 ≤ 1 / 4 := by nlinarith
  have hv : 0 < 1 - s ^ 2 := by linarith
  set x := (2 * s * ⟪z, y⟫ - s ^ 2 * N) / (2 * (1 - s ^ 2)) with hx
  set c := (√(1 - s ^ 2))⁻¹ ^ r with hc
  have hq : |⟪z, y⟫| ≤ N / 2 := (abs_real_inner_le_norm z y).trans (by nlinarith [sq_nonneg (‖z‖ - ‖y‖)])
  obtain ⟨q1, q2⟩ := abs_le.mp hq
  have hsq : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hv.le
  have hsq0 : 0 < √(1 - s ^ 2) := Real.sqrt_pos.mpr hv
  have hsq1 : √(1 - s ^ 2) ≤ 1 := by nlinarith
  have hin1 : 1 ≤ (√(1 - s ^ 2))⁻¹ := (one_le_inv₀ hsq0).mpr hsq1
  have hin2 : (√(1 - s ^ 2))⁻¹ ≤ 1 + s ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hsq0]
    have h5 : 1 - s ^ 2 ≤ √(1 - s ^ 2) := by nlinarith
    have h6 : 1 - s ^ 2 / 2 - s ^ 4 / 2 ≤ √(1 - s ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg s, pow_nonneg h0 4, pow_nonneg h0 6, pow_nonneg h0 8]
    nlinarith [sq_nonneg s, pow_nonneg h0 4, pow_nonneg h0 6]
  have hc1 : 1 ≤ c := one_le_pow₀ hin1
  have hc2 : c - 1 ≤ 2 ^ r * r * s ^ 2 := by
    have := pow_sub_one_le_aux r (sq_nonneg s) (by linarith : s ^ 2 ≤ 1)
    linarith [pow_le_pow_left₀ (by positivity) hin2 r]
  have hx1 : |x| ≤ s * N := by
    rw [hx, abs_div, abs_of_pos (by linarith : 0 < 2 * (1 - s ^ 2)), div_le_iff₀ (by linarith), abs_le]
    constructor <;> nlinarith [mul_nonneg h0 hN0, mul_nonneg (mul_nonneg h0 h0) hN0, mul_nonneg h0 (sub_nonneg.mpr q2), mul_nonneg h0 (by linarith : 0 ≤ ⟪z, y⟫ + N / 2),
      mul_nonneg (mul_nonneg h0 hN0) (by linarith : 0 ≤ 1 / 64 - s), mul_nonneg (mul_nonneg h0 hN0) (by linarith : 0 ≤ 1 / 4 - s ^ 2)]
  have hx2 : |x - s * ⟪z, y⟫| ≤ s ^ 2 * N := by
    have e : x - s * ⟪z, y⟫ = s ^ 2 * (2 * s * ⟪z, y⟫ - N) / (2 * (1 - s ^ 2)) := by rw [hx]; field_simp; ring
    rw [e, abs_div, abs_of_pos (by linarith : 0 < 2 * (1 - s ^ 2)), div_le_iff₀ (by linarith), abs_mul, abs_of_nonneg (sq_nonneg s), mul_assoc (s ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr q2), mul_nonneg h0 (by linarith : 0 ≤ ⟪z, y⟫ + N / 2), mul_nonneg hN0 (by linarith : 0 ≤ 1 / 64 - s), mul_nonneg hN0 (by linarith : 0 ≤ 1 / 4 - s ^ 2)]
  have he1 : Real.exp |x| ≤ Real.exp (N / 64) := Real.exp_le_exp.mpr (hx1.trans (by nlinarith))
  have he2 : Real.exp x ≤ Real.exp (N / 32) := Real.exp_le_exp.mpr ((le_abs_self x).trans (hx1.trans (by nlinarith)))
  have hE : 1 ≤ Real.exp (N / 32) := Real.one_le_exp (by positivity)
  have hN1 : N ≤ 128 * Real.exp (N / 32) := by have := Real.add_one_le_exp (N / 32); linarith
  have hN2 : N ^ 2 * Real.exp (N / 64) ≤ 128 ^ 2 * Real.exp (N / 32) := by
    have h3 : N ≤ 128 * Real.exp (N / 128) := by have := Real.add_one_le_exp (N / 128); linarith
    calc N ^ 2 * Real.exp (N / 64) ≤ (128 * Real.exp (N / 128)) ^ 2 * Real.exp (N / 64) := by gcongr
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have ht : |Real.exp x - 1 - x| ≤ x ^ 2 * Real.exp |x| := exp_second x
  have ht2 : x ^ 2 * Real.exp |x| ≤ 128 ^ 2 * s ^ 2 * Real.exp (N / 32) := by
    have : x ^ 2 ≤ (s * N) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx1 2
    calc x ^ 2 * Real.exp |x| ≤ (s * N) ^ 2 * Real.exp (N / 64) := by gcongr
      _ = s ^ 2 * (N ^ 2 * Real.exp (N / 64)) := by ring
      _ ≤ s ^ 2 * (128 ^ 2 * Real.exp (N / 32)) := by gcongr
      _ = _ := by ring
  have hg : glass s z y - 1 - s * ⟪z, y⟫ = (c - 1) * Real.exp x + (Real.exp x - 1 - x) + (x - s * ⟪z, y⟫) := by
    rw [glass]; ring
  rw [hg]
  calc _ ≤ |(c - 1) * Real.exp x| + |Real.exp x - 1 - x| + |x - s * ⟪z, y⟫| := abs_add_three _ _ _
    _ ≤ 2 ^ r * r * s ^ 2 * Real.exp (N / 32) + 128 ^ 2 * s ^ 2 * Real.exp (N / 32) + s ^ 2 * (128 * Real.exp (N / 32)) := by
        refine add_le_add_three ?_ (ht.trans ht2) (hx2.trans (by gcongr))
        rw [abs_mul, abs_of_nonneg (by linarith), abs_of_pos (Real.exp_pos _)]
        gcongr
    _ = _ := by ring

theorem glass_bdd {s : ℝ} (hs : s ^ 2 < 1) (z : Ev r) : Bdd (glass s z) := by
  have hv : 0 < 2 * (1 - s ^ 2) := by linarith
  refine ⟨glass_meas s z, (√(1 - s ^ 2))⁻¹ ^ r * Real.exp (‖z‖ ^ 2 / (2 * (1 - s ^ 2))), fun y => ?_⟩
  rw [abs_of_nonneg (glass_nonneg s z y), glass]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_div_iff_of_pos_right hv).mpr ?_)) (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
  have := norm_sub_sq_real z (s • y)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_right] at this
  nlinarith [sq_nonneg ‖z - s • y‖, sq_nonneg (s * ‖z‖)]

theorem exp_sq_int {s : ℝ} (hs : s < 1 / 2) : Integrable (fun x : Ev r => Real.exp (s * ‖x‖ ^ 2)) (stdGaussian (Ev r)) := by
  have := gauss_sq_int (r := r) (s := 2 * s) (by linarith)
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only; congr 1; ring

/-- **Weak correlation, second order.** For a function without first moments, the mean of its smoothed square
exceeds the square of its mean by at most a multiple of the squared correlation. -/
theorem smooth_near (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 1 / 64 → ∀ g : Ev r → ℝ, Bdd g → (∀ z, ∫ y, g y * ⟪z, y⟫ ∂(stdGaussian (Ev r)) = 0) →
    ∫ z, (∫ w, g (s • z + √(1 - s ^ 2) • w) ∂(stdGaussian (Ev r))) ^ 2 ∂(stdGaussian (Ev r)) ≤
      (∫ y, g y ∂(stdGaussian (Ev r))) ^ 2 + C * s ^ 4 * (∫ y, |g y| * Real.exp (‖y‖ ^ 2 / 32) ∂(stdGaussian (Ev r))) ^ 2 := by
  obtain ⟨C, hC, hk⟩ := glass_near r
  set γ := stdGaussian (Ev r) with hγ
  refine ⟨C ^ 2 * ∫ z : Ev r, Real.exp (1 / 16 * ‖z‖ ^ 2) ∂γ, mul_nonneg (sq_nonneg C) (integral_nonneg fun _ => (Real.exp_pos _).le), fun s h0 h1 g hg h => ?_⟩
  have hs : s ^ 2 < 1 := by nlinarith
  set π := ∫ y, g y ∂γ with hπ
  set I := ∫ y, |g y| * Real.exp (‖y‖ ^ 2 / 32) ∂γ with hI
  obtain ⟨hgm, B, hB⟩ := hg
  have hg : Bdd g := ⟨hgm, B, hB⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let F (z : Ev r) : ℝ := ∫ w, g (s • z + √(1 - s ^ 2) • w) ∂γ
  have hFm : Measurable F := by
    have : Measurable fun p : Ev r × Ev r => g (s • p.1 + √(1 - s ^ 2) • p.2) := hgm.comp (by fun_prop)
    exact this.stronglyMeasurable.integral_prod_right'.measurable
  have hFb (z) : |F z| ≤ B := by
    refine (norm_integral_le_of_norm_le_const (μ := γ) (C := B) (Eventually.of_forall fun w => (Real.norm_eq_abs _).trans_le (hB _))).trans ?_
    simp
  have hF : Bdd F := ⟨hFm, B, hFb⟩
  have ie : Integrable (fun y : Ev r => |g y| * Real.exp (‖y‖ ^ 2 / 32)) γ := by
    have := (exp_sq_int (r := r) (s := 1 / 32) (by norm_num)).bdd_mul (c := B) hgm.abs.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hB y)
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only; congr 2; ring
  have ig := hg.int (γ := γ)
  have il (z : Ev r) : Integrable (fun y => g y * ⟪z, y⟫) γ :=
    (id_int.const_inner z).bdd_mul (c := B) hgm.aestronglyMeasurable (Eventually.of_forall fun y => by simpa using hB y)
  have hmean : ∫ z, F z ∂γ = π := by
    have h2 := rotate_int (E := Ev r) (f := fun p : Ev r × Ev r => g p.1) (hgm.comp measurable_fst).aestronglyMeasurable (Real.arccos s)
    have hc : Real.cos (Real.arccos s) = s := Real.cos_arccos (by linarith) (by linarith)
    have hb : Bdd fun p : Ev r × Ev r => g (arc (Real.arccos s) p) := ⟨hgm.comp (by unfold arc; fun_prop), B, fun p => hB _⟩
    rw [integral_prod _ (hb.int (γ := γ.prod γ))] at h2
    simp only [arc, hc, Real.sin_arccos] at h2
    rw [integral_fun_fst, probReal_univ, one_smul] at h2
    exact h2
  have hd (z : Ev r) : |F z - π| ≤ C * s ^ 2 * I * Real.exp (1 / 32 * ‖z‖ ^ 2) := by
    have h3 : F z - π = ∫ y, g y * (glass s z y - 1 - s * ⟪z, y⟫) ∂γ := by
      have e1 : F z = ∫ y, glass s z y * g y ∂γ := glass_int hs z hgm
      have i1 : Integrable (fun y => glass s z y * g y) γ :=
        ((glass_bdd hs z).mul hg).int
      have e2 : (fun y => g y * (glass s z y - 1 - s * ⟪z, y⟫)) = fun y => (glass s z y * g y - g y) - s * (g y * ⟪z, y⟫) := by funext y; ring
      have i3 : Integrable (fun y => glass s z y * g y - g y) γ := i1.sub ig
      rw [e2, integral_sub i3 ((il z).const_mul s), integral_sub i1 ig, integral_const_mul, h z, e1]; ring
    rw [h3]
    calc _ ≤ ∫ y, |g y * (glass s z y - 1 - s * ⟪z, y⟫)| ∂γ := abs_integral_le_integral_abs
      _ ≤ ∫ y, C * s ^ 2 * Real.exp (1 / 32 * ‖z‖ ^ 2) * (|g y| * Real.exp (‖y‖ ^ 2 / 32)) ∂γ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (ie.const_mul _) (Eventually.of_forall fun y => ?_)
          have := mul_le_mul_of_nonneg_left (hk s h0 h1 z y) (abs_nonneg (g y))
          simp only
          rw [abs_mul]
          refine this.trans (le_of_eq ?_)
          rw [show (‖z‖ ^ 2 + ‖y‖ ^ 2) / 32 = 1 / 32 * ‖z‖ ^ 2 + ‖y‖ ^ 2 / 32 by ring, Real.exp_add]; ring
      _ = _ := by rw [integral_const_mul]; ring
  have hv : ∫ z, F z ^ 2 ∂γ - π ^ 2 = ∫ z, (F z - π) ^ 2 ∂γ := by
    have i2 : Integrable (fun z => F z ^ 2) γ := (hF.mul hF).int.congr (Eventually.of_forall fun z => (_root_.sq (F z)).symm)
    have i4 : Integrable (fun z => 2 * π * F z) γ := hF.int.const_mul _
    have i5 : Integrable (fun z => F z ^ 2 - 2 * π * F z) γ := i2.sub i4
    have e : (fun z => (F z - π) ^ 2) = fun z => (F z ^ 2 - 2 * π * F z) + π ^ 2 := by funext z; ring
    rw [e, integral_add i5 (integrable_const _), integral_sub i2 i4, integral_const_mul, hmean]
    simp; ring
  have h4 : ∫ z, (F z - π) ^ 2 ∂γ ≤ ∫ z, (C * s ^ 2 * I) ^ 2 * Real.exp (1 / 16 * ‖z‖ ^ 2) ∂γ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) ((exp_sq_int (by norm_num)).const_mul _) (Eventually.of_forall fun z => ?_)
    simp only
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hd z) 2).trans (le_of_eq ?_)
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [integral_const_mul] at h4
  have h5 : ∫ z, F z ^ 2 ∂γ ≤ π ^ 2 + (C * s ^ 2 * I) ^ 2 * ∫ z : Ev r, Real.exp (1 / 16 * ‖z‖ ^ 2) ∂γ := by linarith
  refine h5.trans (le_of_eq ?_)
  ring
end Multi
#print axioms Multi.smooth_near
