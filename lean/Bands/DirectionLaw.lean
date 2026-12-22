import Bands.FirstMoment
import Bands.GaussFacts

/-! The angle between a fixed direction and an independent Gaussian direction. In the coordinate
`t`, the ratio of the component along the fixed direction to the length of the rest, the density
is at most a multiple of `(1 + t ^ 2) ^ (-d / 2)`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace Band

/-- The cosine factor `(1 + t ^ 2) ^ (-1/2)`. -/
def cosine (t : ℝ) : ℝ := (√(1 + t ^ 2))⁻¹

lemma cosine_pos (t : ℝ) : 0 < cosine t := by unfold cosine; positivity
lemma cosine_sq (t : ℝ) : cosine t ^ 2 * (1 + t ^ 2) = 1 := by
  rw [cosine, inv_pow, Real.sq_sqrt (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

lemma cosine_cont : Continuous cosine := by
  unfold cosine
  exact Continuous.inv₀ (by fun_prop) fun t => by positivity

lemma gauss_one : gauss 1 = gaussianReal 0 1 := by rw [gauss, Real.toNNReal_one]

/-- Tilting the standard Gaussian density. -/
lemma dens_tilt (t x : ℝ) :
    dens 1 x * Real.exp (-(t ^ 2 * x ^ 2 / 2)) = cosine t * dens (cosine t ^ 2) x := by
  have hc := cosine_pos t
  have h1 := cosine_sq t
  have hpi : 0 < √(2 * Real.pi) := by positivity
  rw [dens, dens, mul_one, Real.sqrt_mul (by positivity) (cosine t ^ 2), Real.sqrt_sq hc.le,
    mul_inv, mul_assoc, ← Real.exp_add]
  have e : -x ^ 2 / (2 * 1) + -(t ^ 2 * x ^ 2 / 2) = -x ^ 2 / (2 * cosine t ^ 2) := by
    rw [eq_div_iff (by positivity)]
    linear_combination (-x ^ 2) * h1
  rw [e]
  field_simp

lemma tilt_zero (t : ℝ) : ∫ x, Real.exp (-(t ^ 2 * x ^ 2 / 2)) ∂gaussianReal 0 1 = cosine t := by
  rw [← gauss_one, integral_gauss one_pos]
  simp_rw [dens_tilt]
  rw [integral_const_mul, dens_total (pow_pos (cosine_pos t) 2), mul_one]

lemma tilt_two (t : ℝ) :
    ∫ x, x ^ 2 * Real.exp (-(t ^ 2 * x ^ 2 / 2)) ∂gaussianReal 0 1 = cosine t ^ 3 := by
  have hc := pow_pos (cosine_pos t) 2
  rw [← gauss_one, integral_gauss one_pos]
  have e : ∀ x, dens 1 x * (x ^ 2 * Real.exp (-(t ^ 2 * x ^ 2 / 2))) =
      cosine t * (dens (cosine t ^ 2) x * x ^ 2) := fun x => by
    linear_combination x ^ 2 * dens_tilt t x
  simp_rw [e]
  rw [integral_const_mul, ← integral_gauss hc, moment_two hc]; ring

variable {m : ℕ}

/-- Independent standard Gaussian coordinates. -/
def coords (m : ℕ) : Measure (Fin m → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (coords m) := by unfold coords; infer_instance

/-- The squared length. -/
def size (y : Fin m → ℝ) : ℝ := ∑ i, y i ^ 2

lemma size_nonneg (y : Fin m → ℝ) : 0 ≤ size y := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma size_cont : Continuous (size : (Fin m → ℝ) → ℝ) := by unfold size; fun_prop

lemma exp_size (t : ℝ) (y : Fin m → ℝ) :
    Real.exp (-(t ^ 2 * size y / 2)) = ∏ i, Real.exp (-(t ^ 2 * y i ^ 2 / 2)) := by
  rw [← Real.exp_sum, size, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]

lemma size_zero (t : ℝ) :
    ∫ y, Real.exp (-(t ^ 2 * size y / 2)) ∂coords m = cosine t ^ m := by
  simp_rw [exp_size]
  rw [coords, integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-(t ^ 2 * x ^ 2 / 2))),
    tilt_zero, Fintype.card_fin]

lemma one_int (t : ℝ) (i j : Fin m) : Integrable (fun x : ℝ =>
    (if j = i then x ^ 2 else 1) * Real.exp (-(t ^ 2 * x ^ 2 / 2))) (gaussianReal 0 1) := by
  have h1 : Integrable (fun x : ℝ => x ^ 2 + 1) (gaussianReal 0 1) := by
    rw [← gauss_one]; exact (pow_int 1 2).add (integrable_const 1)
  refine h1.mono' (by split_ifs <;> exact Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun x => ?_)
  have h2 : Real.exp (-(t ^ 2 * x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ t ^ 2 * x ^ 2 / 2 := by positivity
    linarith)
  have h3 := Real.exp_pos (-(t ^ 2 * x ^ 2 / 2))
  have h4 := sq_nonneg x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos h3]
  split_ifs
  · rw [abs_of_nonneg h4]; nlinarith
  · rw [abs_one]; linarith

lemma term_prod (t : ℝ) (i : Fin m) (y : Fin m → ℝ) :
    y i ^ 2 * Real.exp (-(t ^ 2 * size y / 2)) =
      ∏ j, (if j = i then y j ^ 2 else 1) * Real.exp (-(t ^ 2 * y j ^ 2 / 2)) := by
  rw [Finset.prod_mul_distrib, ← exp_size, Finset.prod_ite_eq' Finset.univ i fun j => y j ^ 2,
    if_pos (Finset.mem_univ i)]

lemma term_int (t : ℝ) (i : Fin m) :
    Integrable (fun y : Fin m → ℝ => y i ^ 2 * Real.exp (-(t ^ 2 * size y / 2))) (coords m) := by
  simp_rw [term_prod]
  exact Integrable.fintype_prod_dep fun j => one_int t i j

lemma size_two (t : ℝ) :
    ∫ y, size y * Real.exp (-(t ^ 2 * size y / 2)) ∂coords m = m * cosine t ^ (m + 2) := by
  have h1 : ∀ i : Fin m, ∫ y, y i ^ 2 * Real.exp (-(t ^ 2 * size y / 2)) ∂coords m =
      cosine t ^ (m + 2) := by
    intro i
    simp_rw [term_prod]
    rw [coords, integral_fintype_prod_eq_prod (fun (j : Fin m) (x : ℝ) =>
      (if j = i then x ^ 2 else 1) * Real.exp (-(t ^ 2 * x ^ 2 / 2)))]
    have h2 : ∀ j : Fin m, ∫ x : ℝ, (if j = i then x ^ 2 else 1) * Real.exp (-(t ^ 2 * x ^ 2 / 2))
        ∂gaussianReal 0 1 = (if j = i then cosine t ^ 2 else 1) * cosine t := by
      intro j
      split_ifs
      · rw [tilt_two]; ring
      · simp only [one_mul]; exact tilt_zero t
    simp_rw [h2]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i fun _ => cosine t ^ 2,
      if_pos (Finset.mem_univ i), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  conv_lhs => enter [2, y]; rw [size, Finset.sum_mul]
  have h3 : ∀ y : Fin m → ℝ, ∑ i, y i ^ 2 * Real.exp (-(t ^ 2 * (∑ i, y i ^ 2) / 2)) =
      ∑ i, y i ^ 2 * Real.exp (-(t ^ 2 * size y / 2)) := fun y => rfl
  simp_rw [h3]
  rw [integral_finsetSum _ fun i _ => term_int t i]
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma size_int (t : ℝ) :
    Integrable (fun y : Fin m → ℝ => Real.exp (-(t ^ 2 * size y / 2))) (coords m) ∧
    Integrable (fun y : Fin m → ℝ => size y * Real.exp (-(t ^ 2 * size y / 2))) (coords m) := by
  constructor
  · refine Integrable.of_bound (Continuous.aestronglyMeasurable ?_) 1 (Eventually.of_forall
      fun y => ?_)
    · have := size_cont (m := m); fun_prop
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by
        have : 0 ≤ t ^ 2 * size y / 2 := by have := size_nonneg y; positivity
        linarith)
  · have h : ∀ y : Fin m → ℝ, size y * Real.exp (-(t ^ 2 * size y / 2)) =
        ∑ i, y i ^ 2 * Real.exp (-(t ^ 2 * size y / 2)) := fun y => by
      conv_lhs => rw [size]
      rw [Finset.sum_mul]; rfl
    simp_rw [h]
    exact integrable_finsetSum _ fun i _ => term_int t i

/-- The mean length under the tilted law. -/
lemma length_tilt (hm : 0 < m) (t : ℝ) :
    ∫⁻ y, ENNReal.ofReal (√(size y) * Real.exp (-(t ^ 2 * size y / 2))) ∂coords m ≤
      ENNReal.ofReal (√m * cosine t ^ (m + 1)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm'
  have hc := cosine_pos t
  obtain ⟨i1, i2⟩ := size_int (m := m) t
  set A := √m * cosine t / 2
  set B := (2 * √m * cosine t)⁻¹
  have h1 : ∀ y : Fin m → ℝ, √(size y) * Real.exp (-(t ^ 2 * size y / 2)) ≤
      A * Real.exp (-(t ^ 2 * size y / 2)) + B * (size y * Real.exp (-(t ^ 2 * size y / 2))) := by
    intro y
    rw [← mul_assoc, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h2 := Real.sq_sqrt (size_nonneg y)
    set r := √(size y)
    have h3 : A + B * size y - r = (r - √m * cosine t) ^ 2 / (2 * √m * cosine t) := by
      rw [← h2]; simp only [A, B]; field_simp; ring
    have h4 : 0 ≤ (r - √m * cosine t) ^ 2 / (2 * √m * cosine t) := by positivity
    linarith
  have i3 : Integrable (fun y : Fin m → ℝ => A * Real.exp (-(t ^ 2 * size y / 2)) +
      B * (size y * Real.exp (-(t ^ 2 * size y / 2)))) (coords m) :=
    (i1.const_mul A).add (i2.const_mul B)
  refine (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h1 y)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal i3 (Eventually.of_forall fun y => by
    have := size_nonneg y; positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [integral_add (i1.const_mul A) (i2.const_mul B), integral_const_mul, integral_const_mul,
    size_zero, size_two]
  have h5 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt hm'.le
  simp only [A, B]
  field_simp
  linear_combination (-(cosine t ^ 2 * cosine t ^ m)) * h5

/-- The law of the ratio for a fixed length of the other coordinates. -/
lemma ratio_law {F : ℝ → ℝ≥0∞} (hF : Measurable F) {N : ℝ} (hN : 0 < N) :
    ∫⁻ x, F (x / √(x ^ 2 + N)) ∂gaussianReal 0 1 =
      ∫⁻ t, F (t * cosine t) * ENNReal.ofReal ((√(2 * Real.pi))⁻¹ *
        (√N * Real.exp (-(t ^ 2 * N / 2)))) := by
  have hr : 0 < √N := Real.sqrt_pos.2 hN
  have hr2 : √N ^ 2 = N := Real.sq_sqrt hN.le
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF _ _) (by fun_prop)]
  conv_lhs => rw [← Real.smul_map_volume_mul_left hr.ne']
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun t => ?_
  have h1 : √N * t / √((√N * t) ^ 2 + N) = t * cosine t := by
    have : (√N * t) ^ 2 + N = N * (1 + t ^ 2) := by rw [mul_pow, hr2]; ring
    rw [this, Real.sqrt_mul hN.le, cosine]
    field_simp
  simp only [Pi.mul_apply]
  rw [h1, gaussianPDF, gaussianPDFReal_def, abs_of_pos hr, mul_comm (ENNReal.ofReal _) (F _),
    mul_left_comm, ← ENNReal.ofReal_mul hr.le]
  congr 2
  simp only [NNReal.coe_one, mul_one, sub_zero]
  rw [mul_pow, hr2, mul_left_comm]
  congr 3
  ring

/-- The angle density in product coordinates. -/
lemma angle_product {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hm : 0 < m) :
    ∫⁻ y, ∫⁻ x, F (x / √(x ^ 2 + size y)) ∂gaussianReal 0 1 ∂coords m ≤
      ∫⁻ t, F (t * cosine t) * ENNReal.ofReal (√m * cosine t ^ (m + 1)) := by
  have hc := cosine_cont.measurable
  have hs := (size_cont (m := m)).measurable
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have h0 : ∀ᵐ y ∂coords m, 0 < size y := by
    have h1 : (coords m) {0} = 0 := by rw [coords]; exact measure_singleton _
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with y hy
    refine lt_of_le_of_ne (size_nonneg y) fun h => hy ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (y i)).1 h.symm
    exact mem_singleton_iff.2 (funext fun i => by simpa using this i (Finset.mem_univ i))
  rw [lintegral_congr_ae (h0.mono fun y hy => ratio_law hF hy), lintegral_lintegral_swap]
  · refine lintegral_mono fun t => ?_
    simp only
    rw [lintegral_const_mul _ (by fun_prop)]
    refine mul_le_mul' le_rfl ?_
    have hpi : (√(2 * Real.pi))⁻¹ ≤ 1 := by
      refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
      linarith [Real.pi_gt_three]
    refine le_trans (lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_) (length_tilt hm t)
    exact mul_le_of_le_one_left (by positivity) hpi
  · refine Measurable.aemeasurable ?_
    exact (hF.comp (by fun_prop)).mul (by fun_prop)

/-- **Law of the angle.** The cosine of the angle between a fixed direction and a Gaussian vector
in dimension `m + 1` has the density bound of the sphere. -/
theorem angle_law {F : ℝ → ℝ≥0∞} (hF : Measurable F) (hm : 0 < m)
    {θ : EuclideanSpace ℝ (Fin (m + 1))} (hθ : ‖θ‖ = 1) :
    ∫⁻ g, F (inner ℝ θ g / ‖g‖) ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ≤
      ∫⁻ t, F (t * cosine t) * ENNReal.ofReal (√m * cosine t ^ (m + 1)) := by
  refine le_trans (le_of_eq ?_) (angle_product hF hm)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (m + 1)) (E := EuclideanSpace ℝ (Fin (m + 1))) (by simp) (v := fun _ => θ) (s := {0})
    ⟨fun i => by simp [hθ], fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hb0 : b 0 = θ := hb 0 rfl
  have h1 : ∀ x : Fin (m + 1) → ℝ, inner ℝ θ (∑ i, x i • b i) = x 0 := by
    intro x
    rw [← hb0]; exact b.orthonormal.inner_right_fintype x 0
  have h2 : ∀ x : Fin (m + 1) → ℝ, ‖∑ i, x i • b i‖ = √(x 0 ^ 2 + size (Fin.tail x)) := by
    intro x
    rw [← Real.sqrt_sq (norm_nonneg _), ← b.sum_sq_norm_inner_right, Fin.sum_univ_succ, size]
    congr 2
    · rw [b.orthonormal.inner_right_fintype, Real.norm_eq_abs, sq_abs]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [b.orthonormal.inner_right_fintype, Real.norm_eq_abs, sq_abs]; rfl
  have hs := (size_cont (m := m)).measurable
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, lintegral_map (by fun_prop) (by fun_prop)]
  simp_rw [h1, h2]
  have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0)
  have hG : Measurable fun z : ℝ × (Fin m → ℝ) => F (z.1 / √(z.1 ^ 2 + size z.2)) := by fun_prop
  have h4 := h3.lintegral_comp hG
  refine Eq.trans ?_ (h4.trans ?_)
  · refine lintegral_congr fun x => ?_
    rfl
  · rw [lintegral_prod_symm _ hG.aemeasurable]; rfl

end Band
