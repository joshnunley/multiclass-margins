import Bands.DirectionLaw
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Two correlated standard normals in the band. The bounds distinguish a small correlation, a
correlation bounded away from one, and nearly parallel directions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace Band

variable {a q s : ℝ}

/-- The probability that `Z` and `q Z + s Z'` both fall in the band. -/
def both (a q s : ℝ) : ℝ :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {z | |z.1| < a ∧ |q * z.1 + s * z.2| < a}

/-- The probability that a shifted normal falls in the band. -/
def shifted (a m s : ℝ) : ℝ := (gaussianReal 0 1).real {z | |m + s * z| < a}

lemma shifted_nonneg (a m s : ℝ) : 0 ≤ shifted a m s := measureReal_nonneg

lemma both_meas (a q s : ℝ) :
    MeasurableSet {z : ℝ × ℝ | |z.1| < a ∧ |q * z.1 + s * z.2| < a} :=
  (measurableSet_lt (f := fun z : ℝ × ℝ => |z.1|) (by fun_prop) measurable_const).inter
    (measurableSet_lt (f := fun z : ℝ × ℝ => |q * z.1 + s * z.2|) (by fun_prop) measurable_const)

lemma shifted_meas (a q s : ℝ) : Measurable fun x => shifted a (q * x) s := by
  have h := measurable_measure_prodMk_left (ν := gaussianReal 0 1)
    (s := {z : ℝ × ℝ | |q * z.1 + s * z.2| < a}) (measurableSet_lt (by fun_prop) measurable_const)
  exact h.ennreal_toReal

lemma shifted_int (a q s : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun x => shifted a (q * x) s) μ :=
  Integrable.of_bound (shifted_meas a q s).aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (shifted_nonneg _ _ _)]; exact measureReal_le_one)

lemma both_eq (a q s : ℝ) :
    both a q s = ∫ x in Ioo (-a) a, shifted a (q * x) s ∂gaussianReal 0 1 := by
  rw [both, measureReal_def, Measure.prod_apply (both_meas a q s),
    ← integral_toReal (measurable_measure_prodMk_left (both_meas a q s)).aemeasurable
      (Eventually.of_forall fun x => measure_lt_top _ _), ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  by_cases hx : x ∈ Ioo (-a) a
  · rw [indicator_of_mem hx, shifted, measureReal_def]
    congr 2
    ext z
    simp only [mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
    exact fun _ => abs_lt.2 hx
  · rw [indicator_of_notMem hx]
    have : Prod.mk x ⁻¹' {z : ℝ × ℝ | |z.1| < a ∧ |q * z.1 + s * z.2| < a} = ∅ := by
      ext z
      simp only [mem_preimage, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd (abs_lt.1 h) hx
    rw [this]; simp

/-! ### Bounds for one normal -/

lemma height_le (x : ℝ) : dens 1 x ≤ 0.4 := by
  refine (dens_le one_pos x).trans ?_
  rw [mul_one, inv_le_comm₀ (by positivity) (by norm_num)]
  refine Real.le_sqrt_of_sq_le ?_
  have := Real.pi_gt_d2
  norm_num; linarith

lemma height_ge {x : ℝ} (hx : |x| ≤ 1) : 0.24 ≤ dens 1 x := by
  have h1 := dens_anti one_pos (x := x) (y := 1) (by rwa [abs_one])
  refine le_trans ?_ h1
  have h2 : √(2 * Real.pi) ≤ 2.51 := by
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d2
    norm_num; linarith
  have h3 : 0.605 ≤ Real.exp (-(1 / 2)) := by
    have h4 : Real.exp (-1) = Real.exp (-(1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    have h5 := Real.exp_neg_one_gt_d9
    rw [h4] at h5
    by_contra! h
    have := pow_lt_pow_left₀ h (Real.exp_pos _).le two_ne_zero
    norm_num at this h5; linarith
  have h4 : 1 / 2.51 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [one_div]; exact inv_anti₀ (by positivity) h2
  rw [dens, mul_one, show (-1 ^ 2 / (2 * 1) : ℝ) = -(1 / 2) by norm_num]
  calc (0.24 : ℝ) ≤ 1 / 2.51 * 0.605 := by norm_num
    _ ≤ _ := mul_le_mul h4 h3 (by norm_num) (by positivity)

lemma real_dens (A : Set ℝ) (hA : MeasurableSet A) :
    (gaussianReal 0 1).real A = ∫ x in A, dens 1 x := by
  have h := setIntegral_const (μ := gaussianReal 0 1) (s := A) (1 : ℝ)
  rw [smul_eq_mul, mul_one] at h
  rw [← h, ← integral_indicator hA, ← gauss_one, integral_gauss one_pos, ← integral_indicator hA]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ A <;> simp [hx]

lemma interval_le {u v : ℝ} (h : u ≤ v) : (gaussianReal 0 1).real (Ioo u v) ≤ 0.4 * (v - u) := by
  rw [real_dens _ measurableSet_Ioo]
  refine (setIntegral_mono_on (dens_int one_pos).integrableOn (integrableOn_const (by simp))
    measurableSet_Ioo fun x _ => height_le x).trans (le_of_eq ?_)
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 h),
    smul_eq_mul, mul_comm]

lemma interval_ge {u v : ℝ} (h : u ≤ v) (hu : -1 ≤ u) (hv : v ≤ 1) :
    0.24 * (v - u) ≤ (gaussianReal 0 1).real (Ioo u v) := by
  rw [real_dens _ measurableSet_Ioo]
  refine le_trans (le_of_eq ?_) (setIntegral_mono_on (integrableOn_const (by simp))
    (dens_int one_pos).integrableOn measurableSet_Ioo fun x hx =>
      height_ge (abs_le.2 ⟨hu.trans hx.1.le, hx.2.le.trans hv⟩))
  rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.2 h),
    smul_eq_mul, mul_comm]

lemma band_le (ha : 0 ≤ a) : band a ≤ 0.8 * a := by
  have := interval_le (show -a ≤ a by linarith)
  rw [band]; linarith

lemma band_ge (ha : 0 ≤ a) (ha1 : a ≤ 1) : 0.48 * a ≤ band a := by
  have := interval_ge (show -a ≤ a by linarith) (by linarith) ha1
  rw [band]; linarith

/-- A normal with standard deviation `s`. -/
lemma shifted_le (ha : 0 ≤ a) (hs : 0 < s) (m : ℝ) : shifted a m s ≤ 0.8 * (a / s) := by
  have h : {z : ℝ | |m + s * z| < a} = Ioo ((-a - m) / s) ((a - m) / s) := by
    ext z
    simp only [mem_ofPred_eq, mem_Ioo, abs_lt, div_lt_iff₀ hs, lt_div_iff₀ hs]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [shifted, h]
  have h1 : (-a - m) / s ≤ (a - m) / s := by gcongr; linarith
  refine (interval_le h1).trans (le_of_eq ?_)
  field_simp; ring

/-- **Moderate angle.** -/
theorem both_moderate (ha : 0 ≤ a) (hs : 0 < s) (q : ℝ) :
    both a q s ≤ band a * (0.8 * (a / s)) := by
  rw [both_eq]
  refine (setIntegral_mono_on (shifted_int a q s _).integrableOn (integrableOn_const (by simp))
    measurableSet_Ioo fun x _ => shifted_le ha hs (q * x)).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, band]

/-- The probability of a deviation by two. -/
def far : ℝ := (gaussianReal 0 1).real (Ici 2)

lemma far_pos : 0 < far := by
  have h1 : (gaussianReal 0 1).real (Ioo 2 3) ≤ far := measureReal_mono (fun x hx => hx.1.le)
  refine lt_of_lt_of_le ?_ h1
  rw [real_dens _ measurableSet_Ioo]
  refine (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => dens_nonneg 1 x)
    (dens_int one_pos).integrableOn).2 ?_
  have h2 : Function.support (dens 1) = univ := by
    ext x; simp only [Function.mem_support, mem_univ, iff_true, dens]; positivity
  rw [h2, univ_inter, Real.volume_Ioo]; norm_num

lemma far_le_one : far ≤ 1 := measureReal_le_one

/-- **Nearly parallel directions.** -/
theorem both_parallel (ha1 : a ≤ 1) (hs : 0 < s) (hsa : s ≤ a) (hq : q ^ 2 + s ^ 2 = 1) :
    both a q s ≤ band a * (1 - 0.3 * far * (s / a)) := by
  have ha : 0 < a := hs.trans_le hsa
  -- the part of the band close to the edge on the side of the correlation
  obtain ⟨σ, hσ, hσq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ q * σ = |q| := by
    rcases le_total 0 q with h | h
    · exact ⟨1, Or.inl rfl, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, Or.inr rfl, by rw [abs_of_nonpos h]; ring⟩
  have hq1 : |q| ≤ 1 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.2 (by nlinarith [sq_nonneg s])
  have hq2 : 1 - |q| ≤ s ^ 2 := by
    have : |q| ^ 2 = 1 - s ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg q]
  obtain ⟨I, hIm, hIa, hIq, hIγ⟩ : ∃ I : Set ℝ, MeasurableSet I ∧ I ⊆ Ioo (-a) a ∧
      (∀ x ∈ I, |q| * (a - s) ≤ q * x) ∧ 0.24 * s ≤ (gaussianReal 0 1).real I := by
    rcases hσ with rfl | rfl
    · refine ⟨Ioo (a - s) a, measurableSet_Ioo, Ioo_subset_Ioo_left (by linarith), fun x hx => ?_, ?_⟩
      · have h1 : q * x = |q| * x := by rw [← hσq, mul_one]
        rw [h1]; exact mul_le_mul_of_nonneg_left hx.1.le (abs_nonneg q)
      · have := interval_ge (show a - s ≤ a by linarith) (by linarith) ha1; linarith
    · refine ⟨Ioo (-a) (-a + s), measurableSet_Ioo, Ioo_subset_Ioo_right (by linarith),
        fun x hx => ?_, ?_⟩
      · have h1 : q * x = -(|q| * x) := by rw [← hσq]; ring
        have h2 := mul_le_mul_of_nonneg_left hx.2.le (abs_nonneg q)
        rw [h1]; linarith
      · have := interval_ge (show -a ≤ -a + s by linarith) (by linarith) (by linarith); linarith
  have h1 : ∀ x ∈ Ioo (-a) a, shifted a (q * x) s ≤ 1 - I.indicator (fun _ => far) x := by
    intro x _
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx, far, ← probReal_compl_eq_one_sub measurableSet_Ici]
      refine measureReal_mono fun z hz => ?_
      rw [mem_compl_iff, mem_Ici, not_le]
      by_contra! h2
      have h3 := hIq x hx
      have hz : |q * x + s * z| < a := hz
      have h4 := (abs_lt.1 hz).2
      have h5 := mul_le_mul_of_nonneg_left h2 hs.le
      have h6 : a * (1 - |q|) ≤ a * s ^ 2 := mul_le_mul_of_nonneg_left hq2 ha.le
      have h7 : a * s ^ 2 ≤ s := by
        have : a * s ≤ 1 := mul_le_one₀ ha1 hs.le (hsa.trans ha1)
        nlinarith
      have h8 : |q| * s ≤ s := mul_le_of_le_one_left hs.le hq1
      linarith
    · rw [indicator_of_notMem hx, sub_zero]; exact measureReal_le_one
  have i1 : IntegrableOn (I.indicator fun _ => far) (Ioo (-a) a) (gaussianReal 0 1) :=
    ((integrable_const far).indicator hIm).integrableOn
  have i0 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-a) a) (gaussianReal 0 1) :=
    integrableOn_const (by simp)
  have h2 : both a q s ≤ band a - far * (gaussianReal 0 1).real I := by
    rw [both_eq]
    refine (setIntegral_mono_on (shifted_int a q s _).integrableOn (i0.sub i1)
      measurableSet_Ioo h1).trans (le_of_eq ?_)
    simp only [Pi.sub_apply]
    rw [integral_sub i0 i1, setIntegral_indicator hIm, inter_eq_self_of_subset_right hIa,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, band, mul_comm far]
  have h3 := band_le ha.le
  have h4 : band a * (0.3 * far * (s / a)) ≤ 0.24 * (far * s) := by
    calc band a * (0.3 * far * (s / a)) ≤ 0.8 * a * (0.3 * far * (s / a)) := by
          have := far_pos; gcongr
      _ = _ := by field_simp; ring
  have h5 := mul_le_mul_of_nonneg_left hIγ far_pos.le
  linarith

/-! ### Small correlation -/

lemma shifted_law (hs : 0 < s) (m : ℝ) : shifted a m s = ∫ y in Ioo (-a) a, dens (s ^ 2) (y - m) := by
  have h1 : (gaussianReal 0 1).map (fun z => m + s * z) = gaussianReal m (s ^ 2).toNNReal := by
    have e : (fun z => m + s * z) = (fun y => m + y) ∘ fun z => s * z := rfl
    rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), scaled_law, gaussianReal_map_const_add,
      zero_add]
  have h2 : {z : ℝ | |m + s * z| < a} = (fun z => m + s * z) ⁻¹' Ioo (-a) a := by
    ext z; simp [abs_lt]
  have hv : (s ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (by positivity)).ne'
  rw [shifted, h2, measureReal_def, ← Measure.map_apply (by fun_prop) measurableSet_Ioo, h1,
    gaussianReal_apply_eq_integral _ hv, ENNReal.toReal_ofReal
      (setIntegral_nonneg measurableSet_Ioo fun y _ => gaussianPDFReal_nonneg _ _ _)]
  refine setIntegral_congr_fun measurableSet_Ioo fun y _ => ?_
  simp only [gaussianPDFReal_def, dens, Real.coe_toNNReal _ (sq_nonneg s)]

lemma tilted_band (c : ℝ) :
    ∫ y in Ioo (-a) a, dens 1 y * Real.exp (c * y) ≤ band a * Real.exp (c ^ 2 * a ^ 2 / 2) := by
  have hc : Continuous fun y => dens 1 y * Real.exp (c * y) := (dens_cont 1).mul (by fun_prop)
  have hc' : Continuous fun y => dens 1 y * Real.exp (-(c * y)) := (dens_cont 1).mul (by fun_prop)
  have i1 : IntegrableOn (fun y => dens 1 y * Real.exp (c * y)) (Ioo (-a) a) :=
    (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have i2 : IntegrableOn (fun y => dens 1 y * Real.exp (-(c * y))) (Ioo (-a) a) :=
    (hc'.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have e : ∫ y in Ioo (-a) a, dens 1 y * Real.exp (c * y) =
      ∫ y in Ioo (-a) a, dens 1 y * Real.exp (-(c * y)) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have : -y ∈ Ioo (-a) a ↔ y ∈ Ioo (-a) a := by
      simp only [mem_Ioo]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    simp only [indicator, this, dens_neg, mul_neg]
  have h1 : 2 * ∫ y in Ioo (-a) a, dens 1 y * Real.exp (c * y) =
      ∫ y in Ioo (-a) a, dens 1 y * (2 * Real.cosh (c * y)) := by
    rw [two_mul]
    nth_rw 2 [e]
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [Real.cosh_eq]; ring
  have h2 : ∫ y in Ioo (-a) a, dens 1 y * (2 * Real.cosh (c * y)) ≤
      ∫ y in Ioo (-a) a, dens 1 y * (2 * Real.exp (c ^ 2 * a ^ 2 / 2)) := by
    refine setIntegral_mono_on ?_ ((dens_int one_pos).mul_const _).integrableOn measurableSet_Ioo
      fun y hy => ?_
    · exact (((dens_cont 1).mul (by fun_prop)).integrableOn_Icc).mono_set Ioo_subset_Icc_self
    · refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.2 ?_)) zero_le_two) (dens_nonneg 1 y)
      have : y ^ 2 ≤ a ^ 2 := by
        rw [← sq_abs y, ← sq_abs a]
        exact pow_le_pow_left₀ (abs_nonneg y) ((abs_lt.2 hy).le.trans (le_abs_self a)) 2
      rw [mul_pow]; gcongr
  rw [integral_mul_const, ← real_dens _ measurableSet_Ioo] at h2
  rw [band]; linarith

/-- **Small correlation.** -/
theorem both_small (ha1 : a ≤ 1) (hs : 0 < s) (hq : q ^ 2 + s ^ 2 = 1) (hq4 : q ^ 2 ≤ 1 / 4) :
    both a q s ≤ band a ^ 2 * Real.exp (2 * q ^ 2) := by
  have hs2 : 3 / 4 ≤ s ^ 2 := by linarith
  have h1 : s⁻¹ ≤ Real.exp (2 / 3 * q ^ 2) := by
    have h2 : (s⁻¹) ^ 2 ≤ Real.exp (2 / 3 * q ^ 2) ^ 2 := by
      have h3 : (s⁻¹) ^ 2 ≤ 1 + 4 / 3 * q ^ 2 := by
        rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
        have : s ^ 2 = 1 - q ^ 2 := by linarith
        rw [this]; nlinarith [sq_nonneg q]
      rw [← Real.exp_nat_mul]
      refine h3.trans ((le_of_eq ?_).trans (Real.add_one_le_exp _))
      push_cast; ring
    exact le_of_sq_le_sq h2 (Real.exp_pos _).le
  have key : ∀ x ∈ Ioo (-a) a, shifted a (q * x) s ≤ band a * Real.exp (2 * q ^ 2) := by
    intro x hx
    have ha : 0 < a := by linarith [hx.1, hx.2]
    set c := q * x / s ^ 2 with hc
    have h2 : ∀ y, dens (s ^ 2) (y - q * x) ≤ s⁻¹ * (dens 1 y * Real.exp (c * y)) := by
      intro y
      rw [dens, dens, Real.sqrt_mul (by positivity) (s ^ 2), Real.sqrt_sq hs.le, mul_one, mul_inv,
        mul_right_comm, mul_comm _ s⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
      rw [← Real.exp_add, Real.exp_le_exp, ← sub_nonneg]
      have e : -y ^ 2 / (2 * 1) + c * y - -(y - q * x) ^ 2 / (2 * s ^ 2) =
          (q ^ 2 * (y ^ 2 + x ^ 2)) / (2 * s ^ 2) := by
        rw [hc]; field_simp; linear_combination (-y ^ 2) * hq
      rw [e]; positivity
    have h3 : c ^ 2 * a ^ 2 / 2 ≤ q ^ 2 := by
      have hx2 : x ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg x) ((abs_lt.2 hx).le.trans ha1)
      have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha.le ha1
      have h4 : c ^ 2 = q ^ 2 * x ^ 2 / (s ^ 2) ^ 2 := by rw [hc, div_pow, mul_pow]
      have h5 : 9 / 16 ≤ (s ^ 2) ^ 2 := by nlinarith
      have h6 : c ^ 2 ≤ 2 * q ^ 2 := by
        rw [h4, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (sq_nonneg q) (sub_nonneg.2 hx2),
          mul_nonneg (sq_nonneg q) (sub_nonneg.2 h5)]
      nlinarith [sq_nonneg c]
    rw [shifted_law hs]
    calc ∫ y in Ioo (-a) a, dens (s ^ 2) (y - q * x)
        ≤ ∫ y in Ioo (-a) a, s⁻¹ * (dens 1 y * Real.exp (c * y)) := by
          refine setIntegral_mono_on (((dens_int (by positivity)).comp_sub_right _).integrableOn)
            ?_ measurableSet_Ioo fun y _ => h2 y
          exact ((continuous_const.mul ((dens_cont 1).mul (by fun_prop))).integrableOn_Icc).mono_set
            Ioo_subset_Icc_self
      _ ≤ s⁻¹ * (band a * Real.exp (c ^ 2 * a ^ 2 / 2)) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (tilted_band c) (by positivity)
      _ ≤ Real.exp (2 / 3 * q ^ 2) * (band a * Real.exp (q ^ 2)) := by
          have := band_nonneg a
          gcongr
      _ = band a * Real.exp (5 / 3 * q ^ 2) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (band_nonneg a)
          linarith [sq_nonneg q]
  rw [both_eq]
  refine (setIntegral_mono_on (shifted_int a q s _).integrableOn (integrableOn_const (by simp))
    measurableSet_Ioo key).trans (le_of_eq ?_)
  rw [setIntegral_const, smul_eq_mul, ← band]; ring

end Band
