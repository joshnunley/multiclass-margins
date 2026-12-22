import Bands.Envelope

/-! The total integral and the second moment of the envelope, and of the profiles at any time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Band

/-- The integrand of the envelope at a fixed increment, with a weight `|x| ^ n`. -/
def slab (n : ℕ) (u x : ℝ) : ℝ :=
  (Ioo (-u) u).indicator (fun x => |x| ^ n * ((u - |x|) ^ 2 + 1)) x

lemma slab_nonneg (n : ℕ) (u x : ℝ) : 0 ≤ slab n u x :=
  indicator_nonneg (fun _ _ => by positivity) x

lemma slab_eq (n : ℕ) (x g : ℝ) : slab n (1 - g) x =
    |x| ^ n * (max (1 - |x| - g) 0 ^ 2 + (Iio (1 - |x|)).indicator (fun _ => (1 : ℝ)) g) := by
  by_cases h : g < 1 - |x|
  · have h1 : x ∈ Ioo (-(1 - g)) (1 - g) := abs_lt.1 (by linarith)
    rw [slab, indicator_of_mem h1, indicator_of_mem (mem_Iio.2 h), max_eq_left (by linarith)]
    ring
  · have h1 : x ∉ Ioo (-(1 - g)) (1 - g) := fun h1 => h (by linarith [abs_lt.2 h1])
    rw [slab, indicator_of_notMem h1, indicator_of_notMem (fun h2 => h (mem_Iio.1 h2)),
      max_eq_right (by linarith)]
    ring

lemma cover_slab (T : ℝ) (n : ℕ) (x : ℝ) : |x| ^ n * cover T x = ∫ g, slab n (1 - g) x ∂gauss T := by
  have h1 : Integrable ((Iio (1 - |x|)).indicator fun _ => (1 : ℝ)) (gauss T) :=
    (integrable_const _).indicator measurableSet_Iio
  simp_rw [slab_eq]
  rw [integral_const_mul, integral_add (pos_sq_int T _) h1,
    integral_indicator_const _ measurableSet_Iio, cover, part]
  simp

lemma slab_int_right (T : ℝ) (n : ℕ) (x : ℝ) : Integrable (fun g => slab n (1 - g) x) (gauss T) := by
  simp_rw [slab_eq]
  exact ((pos_sq_int T _).add ((integrable_const _).indicator measurableSet_Iio)).const_mul _

lemma slab_measurable (n : ℕ) : Measurable (Function.uncurry fun x g : ℝ => slab n (1 - g) x) := by
  have : (Function.uncurry fun x g : ℝ => slab n (1 - g) x) =
      {z : ℝ × ℝ | |z.1| < 1 - z.2}.indicator
        fun z => |z.1| ^ n * ((1 - z.2 - |z.1|) ^ 2 + 1) := by
    funext z
    simp only [Function.uncurry, slab, indicator, mem_Ioo, ← abs_lt, mem_ofPred_eq]
  rw [this]
  exact Measurable.indicator (by fun_prop) (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The integral over space at a fixed increment. -/
lemma slab_integral (n : ℕ) (u : ℝ) :
    ∫ x, slab n u x = 2 * ∫ x in (0:ℝ)..max u 0, x ^ n * ((u - x) ^ 2 + 1) := by
  set F : ℝ → ℝ := (Iio u).indicator fun y => y ^ n * ((u - y) ^ 2 + 1) with hF
  have h1 : ∀ x, slab n u x = F |x| := by
    intro x
    simp only [slab, hF, indicator, mem_Ioo, mem_Iio, ← abs_lt]
  simp_rw [h1]
  rw [integral_comp_abs, hF, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le (le_max_right _ _), integral_Ioc_eq_integral_Ioo]
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, Ioo_eq_empty (by linarith), Ioo_eq_empty (lt_irrefl _)]
  · rw [max_eq_left h]

lemma slab_int (n : ℕ) (u : ℝ) : Integrable (slab n u) := by
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
  exact ((by fun_prop : Continuous fun x : ℝ => |x| ^ n * ((u - |x|) ^ 2 + 1)).integrableOn_Icc).mono_set
    Ioo_subset_Icc_self

lemma slab_zero_le (u : ℝ) : ∫ x, slab 0 u x ≤ 1 + 2 * u ^ 2 + u ^ 4 / 9 := by
  rw [slab_integral]
  have hd : ∀ x, HasDerivAt (fun x : ℝ => x - (u - x) ^ 3 / 3) (x ^ 0 * ((u - x) ^ 2 + 1)) x := by
    intro x
    convert! (hasDerivAt_id x).sub ((((hasDerivAt_id x).const_sub u).pow 3).div_const 3) using 1
    simp only [id]; ring
  have hc : Continuous fun x : ℝ => x ^ 0 * ((u - x) ^ 2 + 1) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, sub_self, mul_zero]; positivity
  · rw [max_eq_left h]; nlinarith [sq_nonneg (u - 1), sq_nonneg (u - u ^ 2 / 3)]

lemma slab_two_le (u : ℝ) :
    ∫ x, slab 2 u x ≤ u ^ 2 + (1 / 9 + 1 / 10) * u ^ 4 + 1 / 90 * u ^ 6 := by
  rw [slab_integral]
  have hd : ∀ x, HasDerivAt
      (fun x : ℝ => (u ^ 2 + 1) / 3 * x ^ 3 - u / 2 * x ^ 4 + 1 / 5 * x ^ 5)
      (x ^ 2 * ((u - x) ^ 2 + 1)) x := by
    intro x
    convert! (((hasDerivAt_pow 3 x).const_mul ((u ^ 2 + 1) / 3)).sub
      ((hasDerivAt_pow 4 x).const_mul (u / 2))).add ((hasDerivAt_pow 5 x).const_mul (1 / 5)) using 1
    norm_num; ring
  have hc : Continuous fun x : ℝ => x ^ 2 * ((u - x) ^ 2 + 1) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  rcases le_total u 0 with h | h
  · rw [max_eq_right h, sub_self, mul_zero]; positivity
  · rw [max_eq_left h]
    have h1 := mul_nonneg (sq_nonneg u) (sq_nonneg (1 - u / 3))
    have h2 := mul_nonneg (sq_nonneg (u ^ 2)) (sq_nonneg (1 - u / 3))
    nlinarith

lemma moments_shift : ∫ g, (1 - g) ^ 2 ∂gauss 1 = 2 ∧ ∫ g, (1 - g) ^ 4 ∂gauss 1 = 10 ∧
    ∫ g, (1 - g) ^ 6 ∂gauss 1 = 76 := by
  have p := pow_int 1
  have m0 : ∫ g, g ^ 0 ∂gauss 1 = 1 := by simp
  have m1 : ∫ g, g ^ 1 ∂gauss 1 = 0 := by simp
  have m2 := moment_two one_pos
  obtain ⟨m3, m5⟩ := moment_odd
  obtain ⟨m4, m6⟩ := moment_even
  have key : ∀ (N : ℕ) (c : ℕ → ℝ), ∫ g, ∑ k ∈ Finset.range N, c k * g ^ k ∂gauss 1 =
      ∑ k ∈ Finset.range N, c k * ∫ g, g ^ k ∂gauss 1 := by
    intro N c
    rw [integral_finsetSum _ fun k _ => (p k).const_mul _]
    exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  refine ⟨?_, ?_, ?_⟩
  · have e : ∀ g : ℝ, (1 - g) ^ 2 =
        ∑ k ∈ Finset.range 3, (fun k => [1, -2, 1].getD k 0 : ℕ → ℝ) k * g ^ k := by
      intro g; simp [Finset.sum_range_succ]; ring
    simp_rw [e]; rw [key]
    simp [Finset.sum_range_succ, m2]; norm_num
  · have e : ∀ g : ℝ, (1 - g) ^ 4 =
        ∑ k ∈ Finset.range 5, (fun k => [1, -4, 6, -4, 1].getD k 0 : ℕ → ℝ) k * g ^ k := by
      intro g; simp [Finset.sum_range_succ]; ring
    simp_rw [e]; rw [key]
    simp [Finset.sum_range_succ, m2, m3, m4]; norm_num
  · have e : ∀ g : ℝ, (1 - g) ^ 6 =
        ∑ k ∈ Finset.range 7, (fun k => [1, -6, 15, -20, 15, -6, 1].getD k 0 : ℕ → ℝ) k * g ^ k := by
      intro g; simp [Finset.sum_range_succ]; ring
    simp_rw [e]; rw [key]
    simp [Finset.sum_range_succ, m2, m3, m4, m5, m6]; norm_num

/-- Exchange the integrals over space and over the increment. -/
lemma cover_lintegral (T : ℝ) (n : ℕ) :
    ∫⁻ x, ENNReal.ofReal (|x| ^ n * cover T x) =
      ∫⁻ g, ENNReal.ofReal (∫ x, slab n (1 - g) x) ∂gauss T := by
  have h1 : ∀ x, ENNReal.ofReal (|x| ^ n * cover T x) =
      ∫⁻ g, ENNReal.ofReal (slab n (1 - g) x) ∂gauss T := fun x => by
    rw [cover_slab, ofReal_integral_eq_lintegral_ofReal (slab_int_right T n x)
      (Eventually.of_forall fun g => slab_nonneg _ _ _)]
  simp_rw [h1]
  rw [lintegral_lintegral_swap (slab_measurable n).ennreal_ofReal.aemeasurable]
  refine lintegral_congr fun g => ?_
  rw [ofReal_integral_eq_lintegral_ofReal (slab_int n _)
    (Eventually.of_forall fun x => slab_nonneg _ _ _)]

lemma poly_int (T : ℝ) (n : ℕ) : Integrable (fun g => (1 - g) ^ n) (gauss T) := by
  have h : MemLp (fun g : ℝ => 1 - g) (n : ℝ≥0∞) (gauss T) :=
    (memLp_const 1).sub (memLp_id_gaussianReal n)
  refine h.integrable_norm_pow'.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [norm_pow]

lemma cover_lintegral_zero (T : ℝ) : ∫⁻ x, ENNReal.ofReal (cover T x) ≤
    ENNReal.ofReal (∫ g, (1 + 2 * (1 - g) ^ 2 + (1 - g) ^ 4 / 9) ∂gauss T) := by
  have h := cover_lintegral T 0
  simp only [pow_zero, one_mul] at h
  have hi : Integrable (fun g => 1 + 2 * (1 - g) ^ 2 + (1 - g) ^ 4 / 9) (gauss T) :=
    ((integrable_const 1).add ((poly_int T 2).const_mul 2)).add ((poly_int T 4).div_const 9)
  rw [h, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun g => by positivity)]
  exact lintegral_mono fun g => ENNReal.ofReal_le_ofReal (slab_zero_le _)

/-- The two integrals of the envelope at time one. -/
theorem cover_bounds : ∫⁻ x, ENNReal.ofReal (cover 1 x) ≤ 8 ∧
    ∫⁻ x, ENNReal.ofReal (x ^ 2 * cover 1 x) ≤ 32 := by
  obtain ⟨m2, m4, m6⟩ := moments_shift
  constructor
  · refine (cover_lintegral_zero 1).trans ?_
    have j1 : Integrable (fun g : ℝ => 1 + 2 * (1 - g) ^ 2) (gauss 1) :=
      (integrable_const 1).add ((poly_int 1 2).const_mul 2)
    rw [integral_add j1 ((poly_int 1 4).div_const 9),
      integral_add (integrable_const 1) ((poly_int 1 2).const_mul 2), integral_const_mul,
      integral_div, m2, m4]
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by simp]
    refine ENNReal.ofReal_le_ofReal ?_
    simp; norm_num
  · have h := cover_lintegral 1 2
    simp only [sq_abs] at h
    have j1 : Integrable (fun g : ℝ => (1 - g) ^ 2 + (1 / 9 + 1 / 10) * (1 - g) ^ 4) (gauss 1) :=
      (poly_int 1 2).add ((poly_int 1 4).const_mul _)
    have hi : Integrable (fun g : ℝ => (1 - g) ^ 2 + (1 / 9 + 1 / 10) * (1 - g) ^ 4 +
        1 / 90 * (1 - g) ^ 6) (gauss 1) := j1.add ((poly_int 1 6).const_mul _)
    rw [h]
    refine (lintegral_mono fun g => ENNReal.ofReal_le_ofReal (slab_two_le _)).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun g => by positivity),
      integral_add j1 ((poly_int 1 6).const_mul _), integral_add (poly_int 1 2)
        ((poly_int 1 4).const_mul _), integral_const_mul, integral_const_mul, m2, m4, m6,
      show (32 : ℝ≥0∞) = ENNReal.ofReal 32 by simp]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Band
