import Tails
import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! The position of a Gaussian direction relative to a fixed subspace: exponential moments of the two
orthogonal parts, the chance to be close to the subspace, and the moments of the inverse distance. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem line_sq {c : ℝ} (hc : c < 1) : ∫ y : ℝ, Real.exp (c * y ^ 2 / 2) ∂(gaussianReal 0 1) = √((1 - c)⁻¹) := by
  have h := gauss_sq (r := 1) hc
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)] at h
  have e (x : Fin 1 → ℝ) : Real.exp (c * ‖(toLp 2 x : Ev 1)‖ ^ 2 / 2) = ∏ i, Real.exp (c * x i ^ 2 / 2) := by
    rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_div]
  simp_rw [e] at h
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ => gaussianReal 0 1) (f := fun _ (y : ℝ) => Real.exp (c * y ^ 2 / 2))] at h
  simpa using h

theorem line_sq_int {c : ℝ} (hc : c < 1) : Integrable (fun y : ℝ => Real.exp (c * y ^ 2 / 2)) (gaussianReal 0 1) := by
  by_contra hh
  have := line_sq hc
  rw [integral_undef hh] at this
  exact (Real.sqrt_pos.mpr (inv_pos.mpr (sub_pos.mpr hc))).ne this

/-- The part of a vector off a subspace. -/
def off (W : Submodule ℝ E) (x : E) : ℝ := ‖x - W.starProjection x‖

theorem off_cont (W : Submodule ℝ E) : Continuous (off W) := by unfold off; fun_prop

theorem off_nonneg (W : Submodule ℝ E) (x : E) : 0 ≤ off W x := norm_nonneg _

theorem off_sq (W : Submodule ℝ E) (x : E) : ‖x‖ ^ 2 = ‖W.starProjection x‖ ^ 2 + off W x ^ 2 := by
  rw [Submodule.norm_sq_eq_add_norm_sq_starProjection x W, off, Submodule.starProjection_orthogonal_val]

theorem off_le (W : Submodule ℝ E) (x : E) : off W x ≤ ‖x‖ := by
  have := off_sq W x
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖W.starProjection x‖]) (norm_nonneg _)

theorem off_min (W : Submodule ℝ E) (x : E) {w : E} (hw : w ∈ W) : off W x ≤ ‖x - w‖ := by
  rw [off, Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : W)

/-- The two orthogonal parts of a Gaussian vector have separate exponential moments. -/
theorem split_sq (W : Submodule ℝ E) {c₁ c₂ : ℝ} (h₁ : c₁ < 1) (h₂ : c₂ < 1) :
    Integrable (fun x => Real.exp ((c₁ * ‖W.starProjection x‖ ^ 2 + c₂ * off W x ^ 2) / 2)) (stdGaussian E) ∧
    ∫ x, Real.exp ((c₁ * ‖W.starProjection x‖ ^ 2 + c₂ * off W x ^ 2) / 2) ∂(stdGaussian E) =
      √((1 - c₁)⁻¹) ^ Module.finrank ℝ W * √((1 - c₂)⁻¹) ^ Module.finrank ℝ Wᗮ := by
  let b₁ := stdOrthonormalBasis ℝ W
  let b₂ := stdOrthonormalBasis ℝ Wᗮ
  let b : OrthonormalBasis (Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ)) ℝ E := (b₁.prod b₂).map W.orthogonalDecomposition.symm
  have e1 (i) : b (Sum.inl i) = b₁ i := by
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.symm_apply_eq, OrthonormalBasis.prod_apply]
    simp [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero (b₁ i).2]
  have e2 (i) : b (Sum.inr i) = b₂ i := by
    simp only [b, OrthonormalBasis.map_apply, LinearIsometryEquiv.symm_apply_eq, OrthonormalBasis.prod_apply]
    simp [Submodule.orthogonalDecomposition_apply, Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (b₂ i).2]
  let c : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ) → ℝ := Sum.elim (fun _ => c₁) (fun _ => c₂)
  have hc (i) : c i < 1 := by rcases i with i | i <;> assumption
  have key (y : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ) → ℝ) :
      Real.exp ((c₁ * ‖W.starProjection (∑ i, y i • b i)‖ ^ 2 + c₂ * off W (∑ i, y i • b i) ^ 2) / 2) = ∏ i, Real.exp (c i * y i ^ 2 / 2) := by
    have h1 : ∑ i, y i • b i = (∑ i, y (Sum.inl i) • (b₁ i : E)) + ∑ i, y (Sum.inr i) • (b₂ i : E) := by
      rw [Fintype.sum_sum_type]; simp only [e1, e2]
    have m1 : ∑ i, y (Sum.inl i) • (b₁ i : E) ∈ W := Submodule.sum_mem _ fun i _ => W.smul_mem _ (b₁ i).2
    have m2 : ∑ i, y (Sum.inr i) • (b₂ i : E) ∈ Wᗮ := Submodule.sum_mem _ fun i _ => Wᗮ.smul_mem _ (b₂ i).2
    have h2 : W.starProjection (∑ i, y i • b i) = ∑ i, y (Sum.inl i) • (b₁ i : E) := by
      rw [h1, map_add, Submodule.starProjection_eq_self_iff.mpr m1, (Submodule.starProjection_apply_eq_zero_iff W).mpr m2, add_zero]
    have o1 : Orthonormal ℝ fun i => (b₁ i : E) := b₁.orthonormal.comp_linearIsometry W.subtypeₗᵢ
    have o2 : Orthonormal ℝ fun i => (b₂ i : E) := b₂.orthonormal.comp_linearIsometry Wᗮ.subtypeₗᵢ
    have n1 : ‖∑ i, y (Sum.inl i) • (b₁ i : E)‖ ^ 2 = ∑ i, y (Sum.inl i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, o1.inner_sum]; simp [sq]
    have n2 : ‖∑ i, y (Sum.inr i) • (b₂ i : E)‖ ^ 2 = ∑ i, y (Sum.inr i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, o2.inner_sum]; simp [sq]
    rw [off, h2, n1]
    have h3 : ∑ i, y i • b i - ∑ i, y (Sum.inl i) • (b₁ i : E) = ∑ i, y (Sum.inr i) • (b₂ i : E) := by rw [h1]; abel
    rw [h3, n2, ← Real.exp_sum, Fintype.sum_sum_type]
    congr 1
    simp only [c, Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, add_div]
  have hcont : Continuous fun x : E => Real.exp ((c₁ * ‖W.starProjection x‖ ^ 2 + c₂ * off W x ^ 2) / 2) := by
    have := off_cont W; fun_prop
  have hm : Measurable fun y : Fin (Module.finrank ℝ W) ⊕ Fin (Module.finrank ℝ Wᗮ) → ℝ => ∑ i, y i • b i := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b]
  constructor
  · rw [integrable_map_measure hcont.aestronglyMeasurable hm.aemeasurable]
    refine (Integrable.fintype_prod (μ := fun _ => gaussianReal 0 1) (f := fun i (x : ℝ) => Real.exp (c i * x ^ 2 / 2)) fun i => line_sq_int (hc i)).congr
      (Eventually.of_forall fun y => (key y).symm)
  · rw [integral_map hm.aemeasurable hcont.aestronglyMeasurable]
    simp_rw [key]
    rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ => gaussianReal 0 1) (f := fun i (x : ℝ) => Real.exp (c i * x ^ 2 / 2))]
    simp_rw [line_sq (hc _)]
    rw [Fintype.prod_sum_type]
    simp [c]

/-- A bound for an event on which the exponent is not negative. -/
theorem event_sq (W : Submodule ℝ E) {c₁ c₂ : ℝ} (h₁ : c₁ < 1) (h₂ : c₂ < 1) {A : Set E}
    (hA : ∀ x ∈ A, 0 ≤ c₁ * ‖W.starProjection x‖ ^ 2 + c₂ * off W x ^ 2) :
    stdGaussian E A ≤ ENNReal.ofReal (√((1 - c₁)⁻¹) ^ Module.finrank ℝ W * √((1 - c₂)⁻¹) ^ Module.finrank ℝ Wᗮ) := by
  obtain ⟨i, e⟩ := split_sq W h₁ h₂
  rw [← e, ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have hm : Measurable fun x : E => ENNReal.ofReal (Real.exp ((c₁ * ‖W.starProjection x‖ ^ 2 + c₂ * off W x ^ 2) / 2)) := by
    have := (off_cont W).measurable; fun_prop
  have h := mul_meas_ge_le_lintegral (μ := stdGaussian E) hm 1
  rw [one_mul] at h
  refine (measure_mono fun x hx => ?_).trans h
  show 1 ≤ ENNReal.ofReal _
  rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
  exact div_nonneg (hA x hx) two_pos.le

theorem finrank_off (W : Submodule ℝ E) : Module.finrank ℝ Wᗮ = Module.finrank ℝ E - Module.finrank ℝ W := by
  have := Submodule.finrank_add_finrank_orthogonal W; omega

/-- **A Gaussian direction is rarely close to a fixed subspace.** -/
theorem off_small (W : Submodule ℝ E) {k : ℕ} (hk : Module.finrank ℝ W ≤ k) (hd : k ≤ Module.finrank ℝ E) {ε : ℝ} (h0 : 0 < ε) (h1 : ε ≤ 1) :
    stdGaussian E {x | off W x ≤ ε * ‖x‖} ≤ ENNReal.ofReal (√2 ^ Module.finrank ℝ E * ε ^ (Module.finrank ℝ E - k)) := by
  have hε : 0 < ε ^ 2 := by positivity
  have hε1 : ε ^ 2 ≤ 1 := pow_le_one₀ h0.le h1
  refine (event_sq W (c₁ := 1 / 2) (c₂ := -((1 - ε ^ 2) / (2 * ε ^ 2))) (by norm_num) ?_ fun x hx => ?_).trans (ENNReal.ofReal_le_ofReal ?_)
  · have : 0 ≤ (1 - ε ^ 2) / (2 * ε ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  · have h2 : off W x ^ 2 ≤ ε ^ 2 * ‖x‖ ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (off_nonneg W x) hx 2
    rw [off_sq W x] at h2
    have e : 1 / 2 * ‖W.starProjection x‖ ^ 2 + -((1 - ε ^ 2) / (2 * ε ^ 2)) * off W x ^ 2 =
        (ε ^ 2 * ‖W.starProjection x‖ ^ 2 - (1 - ε ^ 2) * off W x ^ 2) / (2 * ε ^ 2) := by field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  · have e1 : ((1:ℝ) - 1 / 2)⁻¹ = 2 := by norm_num
    have e2 : √((1 - -((1 - ε ^ 2) / (2 * ε ^ 2)))⁻¹) ≤ √2 * ε := by
      rw [show √2 * ε = √(2 * ε ^ 2) by rw [Real.sqrt_mul two_pos.le, Real.sqrt_sq h0.le]]
      refine Real.sqrt_le_sqrt ?_
      have e : 1 - -((1 - ε ^ 2) / (2 * ε ^ 2)) = (1 + ε ^ 2) / (2 * ε ^ 2) := by field_simp; ring
      rw [e, inv_div]
      exact div_le_self (by positivity) (by linarith)
    rw [e1, finrank_off]
    set d := Module.finrank ℝ E
    set m := Module.finrank ℝ W
    calc √2 ^ m * √((1 - -((1 - ε ^ 2) / (2 * ε ^ 2)))⁻¹) ^ (d - m) ≤ √2 ^ m * (√2 * ε) ^ (d - m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) e2 _) (by positivity)
      _ = √2 ^ d * ε ^ (d - m) := by rw [mul_pow, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hk.trans hd)]
      _ ≤ √2 ^ d * ε ^ (d - k) := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0.le h1 (Nat.sub_le_sub_left hk d)) (by positivity)

/-- The sine of the angle between a vector and a subspace. -/
def sine (W : Submodule ℝ E) (x : E) : ℝ≥0∞ := ENNReal.ofReal (off W x / ‖x‖)

theorem sine_meas (W : Submodule ℝ E) : Measurable (sine W) := by
  have := (off_cont W).measurable
  unfold sine; fun_prop

theorem sine_le_one (W : Submodule ℝ E) (x : E) : sine W x ≤ 1 := by
  rw [sine, ENNReal.ofReal_le_one]
  exact div_le_one_of_le₀ (off_le W x) (norm_nonneg x)

/-- Powers of an inverse, by dyadic levels. -/
theorem inv_dyadic {X : ℝ≥0∞} (hX : X ≤ 1) (s : ℕ) :
    X⁻¹ ^ s ≤ ∑' i : ℕ, (2:ℝ≥0∞) ^ ((i + 1) * s) * {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator 1 X := by
  rcases eq_or_ne X 0 with rfl | h0
  · have h (i : ℕ) : 1 ≤ (2:ℝ≥0∞) ^ ((i + 1) * s) * {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator 1 0 := by
      rw [indicator_of_mem (by simp), Pi.one_apply, mul_one]; exact one_le_pow₀ one_le_two
    refine le_top.trans (le_trans ?_ (ENNReal.tsum_le_tsum h))
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  have hX' : X ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hX
  have hex : ∃ i : ℕ, (2:ℝ≥0∞)⁻¹ ^ (i + 1) < X := by
    have h := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by norm_num)
    obtain ⟨i, hi⟩ := ((h.comp (tendsto_add_atTop_nat 1)).eventually (gt_mem_nhds (pos_iff_ne_zero.mpr h0))).exists
    exact ⟨i, hi⟩
  classical
  let i := Nat.find hex
  have h1 : (2:ℝ≥0∞)⁻¹ ^ (i + 1) < X := Nat.find_spec hex
  have h2 : X ≤ 2⁻¹ ^ i := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · rw [hi, pow_zero]; exact hX
    · have h3 : ¬(2:ℝ≥0∞)⁻¹ ^ (i - 1 + 1) < X := Nat.find_min hex (Nat.sub_lt hi one_pos)
      rw [show i - 1 + 1 = i by omega, not_lt] at h3; exact h3
  refine le_trans ?_ (ENNReal.le_tsum i)
  rw [indicator_of_mem (show X ∈ {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i} from h2), Pi.one_apply, mul_one, pow_mul]
  refine pow_le_pow_left₀ zero_le ?_ s
  rw [ENNReal.inv_le_iff_inv_le, ENNReal.inv_pow]
  exact h1.le

/-- **Moments of the inverse sine**, up to an exponent just below the codimension. -/
theorem sine_moment (W : Submodule ℝ E) {k s : ℕ} (hk : Module.finrank ℝ W ≤ k) (hs : k + s + 1 = Module.finrank ℝ E) :
    ∫⁻ x, (sine W x)⁻¹ ^ s ∂(stdGaussian E) ≤ 4 ^ Module.finrank ℝ E := by
  set d := Module.finrank ℝ E
  have hm := sine_meas W
  have hset (i : ℕ) : MeasurableSet {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i} := measurableSet_le measurable_id measurable_const
  have h1 (i : ℕ) : ∫⁻ x, (2:ℝ≥0∞) ^ ((i + 1) * s) * {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator 1 (sine W x) ∂(stdGaussian E) ≤ 2 ^ s * ENNReal.ofReal (√2 ^ d) * 2⁻¹ ^ i := by
    have hi : Measurable fun x => {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (sine W x) := (measurable_one.indicator (hset i)).comp hm
    rw [lintegral_const_mul _ hi]
    have e : ∫⁻ x, {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (sine W x) ∂(stdGaussian E) = stdGaussian E {x | sine W x ≤ 2⁻¹ ^ i} := by
      have : (fun x => {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator (1 : ℝ≥0∞ → ℝ≥0∞) (sine W x)) = {x | sine W x ≤ 2⁻¹ ^ i}.indicator 1 := by
        funext x; simp [indicator_apply]
      rw [this]; exact lintegral_indicator_one (hm (hset i))
    have hq : ENNReal.ofReal ((2:ℝ)⁻¹ ^ i) = 2⁻¹ ^ i := by
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    have h3 : stdGaussian E {x | sine W x ≤ 2⁻¹ ^ i} ≤ ENNReal.ofReal (√2 ^ d * ((2:ℝ)⁻¹ ^ i) ^ (d - k)) := by
      refine (measure_mono fun x hx => ?_).trans (off_small W hk (by omega) (ε := (2:ℝ)⁻¹ ^ i) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))
      have hx : ENNReal.ofReal (off W x / ‖x‖) ≤ 2⁻¹ ^ i := hx
      rw [← hq, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hx
      show off W x ≤ _
      rcases (norm_nonneg x).eq_or_lt with h | h
      · rw [← h, mul_zero]; exact (off_le W x).trans h.ge
      · exact (div_le_iff₀ h).mp hx
    rw [e]
    refine (mul_le_mul_right h3 _).trans (le_of_eq ?_)
    rw [show d - k = s + 1 by omega, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity) (s + 1), hq, ← pow_mul, add_mul, one_mul, pow_add, mul_add, mul_one, pow_add]
    have e2 : (2:ℝ≥0∞) ^ (i * s) * 2⁻¹ ^ (i * s) = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
    calc (2:ℝ≥0∞) ^ (i * s) * 2 ^ s * (ENNReal.ofReal (√2 ^ d) * (2⁻¹ ^ (i * s) * 2⁻¹ ^ i))
        = (2 ^ (i * s) * 2⁻¹ ^ (i * s)) * (2 ^ s * ENNReal.ofReal (√2 ^ d) * 2⁻¹ ^ i) := by ring
      _ = _ := by rw [e2, one_mul]
  calc ∫⁻ x, (sine W x)⁻¹ ^ s ∂(stdGaussian E)
      ≤ ∫⁻ x, ∑' i : ℕ, (2:ℝ≥0∞) ^ ((i + 1) * s) * {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator 1 (sine W x) ∂(stdGaussian E) :=
        lintegral_mono fun x => inv_dyadic (sine_le_one W x) s
    _ = ∑' i : ℕ, ∫⁻ x, (2:ℝ≥0∞) ^ ((i + 1) * s) * {Y : ℝ≥0∞ | Y ≤ 2⁻¹ ^ i}.indicator 1 (sine W x) ∂(stdGaussian E) :=
        lintegral_tsum fun i => (((measurable_one.indicator (hset i)).comp hm).const_mul _).aemeasurable
    _ ≤ ∑' i : ℕ, 2 ^ s * ENNReal.ofReal (√2 ^ d) * 2⁻¹ ^ i := ENNReal.tsum_le_tsum h1
    _ = 2 ^ s * ENNReal.ofReal (√2 ^ d) * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ ≤ 2 ^ d * 2 ^ d := by
        have h2 : ENNReal.ofReal (√2 ^ d) ≤ 2 ^ d := by
          rw [ENNReal.ofReal_pow (by positivity)]
          refine pow_le_pow_left₀ zero_le ?_ d
          rw [← ENNReal.ofReal_ofNat]
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
        calc 2 ^ s * ENNReal.ofReal (√2 ^ d) * 2 = 2 ^ (s + 1) * ENNReal.ofReal (√2 ^ d) := by rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul' (pow_le_pow_right₀ one_le_two (by omega)) h2
    _ = 4 ^ d := by rw [← mul_pow]; norm_num
end Multi
#print axioms Multi.sine_moment
