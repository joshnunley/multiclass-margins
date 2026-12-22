import Uniform
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
/-! The Gram-Schmidt frame of Gaussian columns in a fixed flag. It has the uniform law, and it shows
that a uniform frame rarely maps several fixed directions close to several prescribed vectors. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix InnerProductSpace
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

section Schmidt
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {m : ℕ}

theorem gs_def (G : Fin m → E) (n : Fin m) :
    gramSchmidt ℝ G n = G n - ∑ i ∈ Finset.Iio n, (⟪gramSchmidt ℝ G i, G n⟫ / ‖gramSchmidt ℝ G i‖ ^ 2) • gramSchmidt ℝ G i :=
  eq_sub_of_add_eq (gramSchmidt_def'' ℝ G n).symm

theorem gs_congr {G G' : Fin m → E} {n : Fin m} (h : ∀ i ≤ n, G i = G' i) : gramSchmidt ℝ G n = gramSchmidt ℝ G' n := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [gs_def G, gs_def G', h n le_rfl]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_Iio.mp hi
    rw [ih i hi fun j hj => h j (hj.trans hi.le)]

theorem gs_map (L : E →ₗᵢ[ℝ] F) (G : Fin m → E) (n : Fin m) : gramSchmidt ℝ (fun i => L (G i)) n = L (gramSchmidt ℝ G n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [gs_def, gs_def G, map_sub, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [ih i (Finset.mem_Iio.mp hi), L.inner_map_map, L.norm_map, map_smul]

theorem gs_meas [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : Fin m) : Measurable fun G : Fin m → E => gramSchmidt ℝ G n := by
  have := FiniteDimensional.proper ℝ E
  induction n using WellFoundedLT.induction with
  | ind n ih =>
    rw [funext fun G : Fin m → E => gs_def G n]
    refine (measurable_pi_apply n).sub (Finset.measurable_sum _ fun i hi => ?_)
    have := ih i (Finset.mem_Iio.mp hi)
    exact ((Measurable.inner (𝕜 := ℝ) this (measurable_pi_apply n)).div ((Measurable.norm this).pow_const 2)).smul this

/-- The part removed from a vector lies in the span of the earlier vectors, and is orthogonal to the rest. -/
theorem gs_rest (G : Fin m → E) (n : Fin m) : ∃ w ∈ Submodule.span ℝ (G '' Iio n), G n = gramSchmidt ℝ G n + w ∧ ⟪gramSchmidt ℝ G n, w⟫ = 0 := by
  refine ⟨∑ i ∈ Finset.Iio n, (⟪gramSchmidt ℝ G i, G n⟫ / ‖gramSchmidt ℝ G i‖ ^ 2) • gramSchmidt ℝ G i, Submodule.sum_mem _ fun i hi => ?_, gramSchmidt_def'' ℝ G n, ?_⟩
  · refine Submodule.smul_mem _ _ (Submodule.span_mono (image_mono fun j hj => ?_) (gramSchmidt_mem_span ℝ G le_rfl))
    exact lt_of_le_of_lt hj (Finset.mem_Iio.mp hi)
  · rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [real_inner_smul_right, gramSchmidt_orthogonal ℝ G (Finset.mem_Iio.mp hi).ne', mul_zero]

theorem gs_norm_le (G : Fin m → E) (n : Fin m) : ‖gramSchmidt ℝ G n‖ ≤ ‖G n‖ := by
  obtain ⟨w, -, h1, h2⟩ := gs_rest G n
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  conv_rhs => rw [h1, norm_add_sq_real, h2]
  nlinarith [sq_nonneg ‖w‖]

theorem gs_self (G : Fin m → E) (n : Fin m) : ⟪gramSchmidt ℝ G n, G n⟫ = ‖gramSchmidt ℝ G n‖ ^ 2 := by
  obtain ⟨w, -, h1, h2⟩ := gs_rest G n
  conv_lhs => rw [h1, inner_add_right, h2, add_zero, real_inner_self_eq_norm_sq]

theorem gs_unit (G : Fin m → E) (n : Fin m) : gramSchmidtNormed ℝ G n = ‖gramSchmidt ℝ G n‖⁻¹ • gramSchmidt ℝ G n := rfl

theorem gs_ortho {G : Fin m → E} (h : ∀ j, gramSchmidt ℝ G j ≠ 0) : Orthonormal ℝ (gramSchmidtNormed ℝ G) := by
  refine ⟨fun j => ?_, fun i j hij => ?_⟩
  · rw [gs_unit, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (h j))]
  · show ⟪gramSchmidtNormed ℝ G i, gramSchmidtNormed ℝ G j⟫ = 0
    rw [gs_unit, gs_unit, real_inner_smul_left, real_inner_smul_right, gramSchmidt_orthogonal ℝ G hij, mul_zero, mul_zero]
end Schmidt

section Off
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem off_add (W : Submodule ℝ E) (x : E) {w : E} (hw : w ∈ W) : off W (x + w) = off W x := by
  rw [off, off, map_add, Submodule.starProjection_eq_self_iff.mpr hw]; congr 1; abel

theorem off_smul (W : Submodule ℝ E) (c : ℝ) (x : E) : off W (c • x) = |c| * off W x := by
  rw [off, off, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]

theorem off_anti {W W' : Submodule ℝ E} (h : W ≤ W') (x : E) : off W' x ≤ off W x :=
  off_min W' x (h (Submodule.starProjection_apply_mem W x))

theorem off_line {u : E} (hu : ‖u‖ = 1) (x : E) : off (ℝ ∙ u) x = √(‖x‖ ^ 2 - ⟪x, u⟫ ^ 2) := by
  have h := off_sq (ℝ ∙ u) x
  have h1 : ‖(ℝ ∙ u).starProjection x‖ ^ 2 = ⟪x, u⟫ ^ 2 := by
    rw [Submodule.starProjection_unit_singleton ℝ hu, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [h1] at h
  rw [show ‖x‖ ^ 2 - ⟪x, u⟫ ^ 2 = off (ℝ ∙ u) x ^ 2 by linarith, Real.sqrt_sq (off_nonneg _ _)]
end Off

/-- A family of vectors as the columns of a matrix. -/
def cols (w : Fin r → Ev d) : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun k j => w j k

theorem cols_frame {w : Fin r → Ev d} (h : Orthonormal ℝ w) : (cols w)ᵀ * cols w = 1 := by
  ext i j
  have h := orthonormal_iff_ite.mp h j i
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  rw [Matrix.mul_apply, Matrix.one_apply]
  calc _ = ofLp (w i) ⬝ᵥ ofLp (w j) := rfl
    _ = _ := by rw [h]; simp [eq_comm]

/-- The frame that sends the Gram-Schmidt basis of `v` to that of `G`. -/
def flag (v : Fin r → Ev r) (G : Fin r → Ev d) : Matrix (Fin d) (Fin r) ℝ := cols (gramSchmidtNormed ℝ G) * (cols (gramSchmidtNormed ℝ v))ᵀ

theorem flag_app (v : Fin r → Ev r) (G : Fin r → Ev d) (e : Ev r) :
    app (flag v G) e = ∑ j, ⟪gramSchmidtNormed ℝ v j, e⟫ • gramSchmidtNormed ℝ G j := by
  ext k
  rw [flag, app, ← mulVec_mulVec]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  rw [mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl

theorem flag_frame {v : Fin r → Ev r} (hv : LinearIndependent ℝ v) {G : Fin r → Ev d} (hG : ∀ j, gramSchmidt ℝ G j ≠ 0) :
    (flag v G)ᵀ * flag v G = 1 := by
  have h1 := cols_frame (gs_ortho hG)
  have h2 := mul_eq_one_comm.mp (cols_frame (gramSchmidtNormed_orthonormal hv))
  rw [flag, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc _ (cols (gramSchmidtNormed ℝ G)), h1, Matrix.one_mul, h2]

theorem cols_mul (R : Matrix (Fin d) (Fin d) ℝ) (w : Fin r → Ev d) : R * cols w = cols fun j => app R (w j) := by
  ext k j; rfl

/-- An orthogonal matrix as an isometry. -/
def turnBy {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) : Ev d →ₗᵢ[ℝ] Ev d where
  toFun := app R
  map_add' := app_add R
  map_smul' := app_smul R
  norm_map' := app_norm hR

theorem flag_turn {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (v : Fin r → Ev r) (G : Fin r → Ev d) :
    flag v (fun j => app R (G j)) = R * flag v G := by
  rw [flag, flag, ← Matrix.mul_assoc, cols_mul]
  congr 2
  funext j
  have h := gs_map (turnBy hR) G j
  rw [gs_unit, gs_unit, app_smul]
  have h' : gramSchmidt ℝ (fun i => app R (G i)) j = app R (gramSchmidt ℝ G j) := h
  rw [h', app_norm hR]

/-- Independent Gaussian columns. -/
def columns (d r : ℕ) : Measure (Fin r → Ev d) := Measure.pi fun _ => stdGaussian (Ev d)

instance : IsProbabilityMeasure (columns d r) := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin r => stdGaussian (Ev d)))

theorem columns_turn {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) : MeasurePreserving (fun (G : Fin r → Ev d) j => app R (G j)) (columns d r) (columns d r) := by
  refine measurePreserving_pi _ _ fun _ => ?_
  let L : Ev d ≃ₗᵢ[ℝ] Ev d := LinearIsometryEquiv.ofSurjective (turnBy hR) (LinearMap.surjective_of_injective (f := (turnBy hR).toLinearMap) (turnBy hR).injective)
  exact ⟨L.continuous.measurable, stdGaussian_map L⟩

theorem span_dim (G : Fin r → Ev d) (j : Fin r) : Module.finrank ℝ (Submodule.span ℝ (G '' Iio j)) ≤ j := by
  classical
  have e : G '' Iio j = ((Finset.Iio j).image G : Finset (Ev d)) := by simp
  rw [e]
  exact (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans (by simp))

/-- Proper subspaces have no mass. -/
theorem thin_null (W : Submodule ℝ (Ev d)) (h : Module.finrank ℝ W < d) : stdGaussian (Ev d) {x | x ∈ W} = 0 := by
  have hd : Module.finrank ℝ (Ev d) = d := by simp
  have h1 (n : ℕ) : stdGaussian (Ev d) {x | x ∈ W} ≤ ENNReal.ofReal (√2 ^ d) * ENNReal.ofReal ((2:ℝ)⁻¹) ^ n := by
    have hε : (2:ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (measure_mono fun x hx => ?_).trans ((off_small W le_rfl (h.le.trans hd.ge) (ε := (2:ℝ)⁻¹ ^ n) (by positivity) hε).trans ?_)
    · show off W x ≤ _
      rw [off, Submodule.starProjection_eq_self_iff.mpr hx, sub_self, norm_zero]; positivity
    · rw [hd, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_of_le_one (by positivity) hε (by omega)
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (√2 ^ d) * ENNReal.ofReal ((2:ℝ)⁻¹) ^ n) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√2 ^ d)) (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := ENNReal.ofReal ((2:ℝ)⁻¹))
      (by rw [ENNReal.ofReal_lt_one]; norm_num)) (Or.inr ENNReal.ofReal_ne_top)
    rwa [mul_zero] at this
  exact le_antisymm (ge_of_tendsto' h2 h1) zero_le

/-- Gaussian columns are independent. -/
theorem columns_free (h : r ≤ d) : ∀ᵐ G ∂(columns d r), ∀ j, gramSchmidt ℝ G j ≠ 0 := by
  classical
  rw [ae_all_iff]
  intro j
  let T (i : Fin r) (G : Fin r → Ev d) : ℝ≥0∞ := if i = j then {G | gramSchmidt ℝ G j = 0}.indicator 1 G else 1
  have hm : MeasurableSet {G : Fin r → Ev d | gramSchmidt ℝ G j = 0} := (gs_meas j) (measurableSet_singleton 0)
  have hT := chain_le (γ := stdGaussian (Ev d)) T (fun i => if i = j then 0 else 1) (fun i G G' hG => ?_) (fun i G => ?_) (fun i G => ?_) fun i => by split_ifs <;> simp
  · have e0 : ∏ i : Fin r, (if i = j then (0:ℝ≥0∞) else 1) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (if_pos rfl)
    rw [e0] at hT
    have e : (fun G => ∏ i, T i G) = {G | gramSchmidt ℝ G j = 0}.indicator 1 := by
      funext G
      rw [Finset.prod_eq_single j (fun i _ hi => if_neg hi) (fun hj => absurd (Finset.mem_univ j) hj)]
      exact if_pos rfl
    rw [e, lintegral_indicator_one hm, nonpos_iff_eq_zero] at hT
    exact measure_mono_null (fun G hG => not_not.mp hG) hT
  · by_cases hi : i = j
    · subst hi
      simp only [T, if_true, indicator_apply, mem_ofPred_eq, gs_congr hG, Pi.one_apply]
    · simp only [T, if_neg hi]
  · by_cases hi : i = j
    · simp only [T, if_pos hi]
      exact (measurable_one.indicator hm).comp (measurable_update G)
    · simp only [T, if_neg hi]; exact measurable_const
  · by_cases hi : i = j
    · subst hi
      simp only [T, if_true]
      have hm' : MeasurableSet {x | gramSchmidt ℝ (Function.update G i x) i = 0} := (measurable_update G) hm
      have e : (fun x => {G : Fin r → Ev d | gramSchmidt ℝ G i = 0}.indicator (1 : (Fin r → Ev d) → ℝ≥0∞) (Function.update G i x)) =
          {x | gramSchmidt ℝ (Function.update G i x) i = 0}.indicator 1 := by funext x; simp [indicator_apply]
      rw [e, lintegral_indicator_one hm', nonpos_iff_eq_zero]
      refine measure_mono_null (fun x hx => ?_) (thin_null (Submodule.span ℝ (G '' Iio i)) ((span_dim G i).trans_lt (i.2.trans_le h)))
      obtain ⟨w, hw, h1, -⟩ := gs_rest (Function.update G i x) i
      rw [show gramSchmidt ℝ (Function.update G i x) i = 0 from hx, zero_add, Function.update_self] at h1
      have e2 : Function.update G i x '' Iio i = G '' Iio i := image_congr fun k hk => Function.update_of_ne (ne_of_lt hk) _ _
      rw [e2] at hw
      show x ∈ _
      rw [h1]; exact hw
    · simp only [T, if_neg hi]; simp

section Law
variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

theorem flag_meas (v : Fin r → Ev r) : Measurable (flag (d := d) v) := by
  have h1 : Measurable fun G : Fin r → Ev d => cols (gramSchmidtNormed ℝ G) := by
    have : BorelSpace (Fin d → Fin r → ℝ) := inferInstance
    have h2 : Measurable[_, MeasurableSpace.pi] fun G : Fin r → Ev d => (fun k j => gramSchmidtNormed ℝ G j k : Fin d → Fin r → ℝ) := by
      refine measurable_pi_iff.mpr fun k => measurable_pi_iff.mpr fun j => ?_
      have h3 : Measurable fun G : Fin r → Ev d => gramSchmidtNormed ℝ G j := by
        simp only [gs_unit]; exact (gs_meas j).norm.inv.smul (gs_meas j)
      exact (by fun_prop : Measurable fun x : Ev d => x k).comp h3
    have e : ‹MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)› = (MeasurableSpace.pi : MeasurableSpace (Fin d → Fin r → ℝ)) := by
      rw [BorelSpace.measurable_eq (α := Matrix (Fin d) (Fin r) ℝ), BorelSpace.measurable_eq (α := Fin d → Fin r → ℝ)]; rfl
    subst e; exact h2
  exact (continuous_id.matrix_mul continuous_const).measurable.comp h1

/-- **The Gram-Schmidt frame has the uniform law.** -/
theorem flag_invariant {v : Fin r → Ev r} (hv : LinearIndependent ℝ v) (h : r ≤ d) : Projection.Rotation.Invariant ((columns d r).map (flag v)) := by
  have hm := flag_meas (d := d) v
  refine ⟨?_, fun R hR => ?_⟩
  · refine (ae_map_iff hm.aemeasurable (isClosed_eq (by fun_prop) continuous_const).measurableSet).mpr ?_
    exact (columns_free h).mono fun G hG => flag_frame hv hG
  · have hRm : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => R * U := (continuous_const.matrix_mul continuous_id).measurable
    refine ⟨hRm, ?_⟩
    have hc := columns_turn (r := r) hR
    rw [Measure.map_map hRm hm]
    conv_rhs => rw [← hc.map_eq, Measure.map_map hm hc.measurable]
    congr 1
    funext G; exact (flag_turn hR v G).symm
end Law

/-- The earlier columns together with one prescribed vector. -/
def wall (G : Fin r → Ev d) (u : Ev d) (j : Fin r) : Submodule ℝ (Ev d) := Submodule.span ℝ (G '' Iio j) ⊔ ℝ ∙ u

theorem wall_update (G : Fin r → Ev d) (u x : Ev d) (j : Fin r) : wall (Function.update G j x) u j = wall G u j := by
  have e : Function.update G j x '' Iio j = G '' Iio j := image_congr fun k hk => Function.update_of_ne (ne_of_lt hk) _ _
  rw [wall, wall, e]

theorem wall_dim (G : Fin r → Ev d) (u : Ev d) (j : Fin r) : Module.finrank ℝ (wall G u j) ≤ r := by
  have h1 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ (G '' Iio j)) (ℝ ∙ u)
  have h2 := span_dim G j
  have h3 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 := by
    exact (finrank_span_le_card ({u} : Set (Ev d))).trans (by simp)
  have := j.2
  unfold wall; omega

/-- The angle to a prescribed vector is at least a multiple of the sine of one new column. -/
theorem flag_angle {v : Fin r → Ev r} {G : Fin r → Ev d} (hG : ∀ j, gramSchmidt ℝ G j ≠ 0) (u : Ev d) (j : Fin r) :
    ‖gramSchmidt ℝ v j‖ * (off (wall G u j) (G j) / ‖G j‖) ≤ off (ℝ ∙ u) (app (flag v G) (v j)) := by
  set W := wall G u j
  have hp : 0 < ‖gramSchmidt ℝ G j‖ := norm_pos_iff.mpr (hG j)
  have hq (i) (hi : i < j) : gramSchmidtNormed ℝ G i ∈ W := by
    rw [gs_unit]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.span_mono (image_mono fun k hk => lt_of_le_of_lt hk hi) (gramSchmidt_mem_span ℝ G le_rfl)))
  have h1 : app (flag v G) (v j) = ‖gramSchmidt ℝ v j‖ • gramSchmidtNormed ℝ G j + ∑ i ∈ Finset.univ.erase j, ⟪gramSchmidtNormed ℝ v i, v j⟫ • gramSchmidtNormed ℝ G i := by
    rw [flag_app, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    congr 2
    rw [gs_unit, real_inner_smul_left, gs_self]
    rcases eq_or_ne ‖gramSchmidt ℝ v j‖ 0 with h | h
    · rw [h]; simp
    · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
  have h2 : ∑ i ∈ Finset.univ.erase j, ⟪gramSchmidtNormed ℝ v i, v j⟫ • gramSchmidtNormed ℝ G i ∈ W := by
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hi) with h | h
    · exact W.smul_mem _ (hq i h)
    · rw [gs_unit v, real_inner_smul_left, gramSchmidt_inv_triangular ℝ v h, mul_zero, zero_smul]; exact W.zero_mem
  obtain ⟨w, hw, h3, -⟩ := gs_rest G j
  have h4 : off W (G j) = off W (gramSchmidt ℝ G j) := by
    conv_lhs => rw [h3]
    exact off_add W _ (Submodule.mem_sup_left hw)
  have hu : ℝ ∙ u ≤ W := le_sup_right
  refine le_trans ?_ (off_anti hu _)
  refine le_trans (b := ‖gramSchmidt ℝ v j‖ * (‖gramSchmidt ℝ G j‖⁻¹ * off W (gramSchmidt ℝ G j))) ?_ (le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [h4, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hp (gs_norm_le G j)) (off_nonneg _ _)
  · rw [h1, off_add W _ h2, off_smul, gs_unit, off_smul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

/-- **Several images of fixed vectors are rarely close to prescribed vectors at the same time.** The moment
of the product of inverse sines, up to an exponent just below the free dimension, is exponential in it. -/
theorem flag_small {v : Fin r → Ev r} (hv : LinearIndependent ℝ v) (hv1 : ∀ j, ‖v j‖ = 1) : ∃ D : ℝ≥0, 1 ≤ D ∧ ∀ {d s : ℕ}, r + s + 1 = d →
    ∀ [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ],
      Projection.Rotation.Invariant σ → ∀ u : Fin r → Ev d, (∀ j, ‖u j‖ = 1) → ∀ S : Finset (Fin r),
      ∫⁻ U, ∏ j ∈ S, (ENNReal.ofReal √(1 - ⟪app U (v j), u j⟫ ^ 2))⁻¹ ^ s ∂σ ≤ D ^ d := by
  classical
  have hc (j) : 0 < ‖gramSchmidt ℝ v j‖ := norm_pos_iff.mpr (gramSchmidt_ne_zero j hv)
  let K (j : Fin r) : ℝ≥0 := max 1 (Real.toNNReal ‖gramSchmidt ℝ v j‖)⁻¹
  refine ⟨∏ j, K j * 4, Finset.one_le_prod' fun j _ => ?_, ?_⟩
  · exact one_le_mul (le_max_left _ _) (by norm_num)
  intro d s hd _ _ σ _ hσ u hu S
  have hdim : Module.finrank ℝ (Ev d) = d := by simp
  have hφ : Measurable fun U : Matrix (Fin d) (Fin r) ℝ => ∏ j ∈ S, (ENNReal.ofReal √(1 - ⟪app U (v j), u j⟫ ^ 2))⁻¹ ^ s := by
    refine Finset.measurable_prod _ fun j _ => ((ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)).inv.pow_const s)
    have : Continuous fun U : Matrix (Fin d) (Fin r) ℝ => app U (v j) := app_cont.comp (continuous_id.prodMk continuous_const)
    fun_prop
  have := Measure.isProbabilityMeasure_map (μ := columns d r) (flag_meas (d := d) v).aemeasurable
  rw [uniform_unique hσ (flag_invariant hv (by omega)) hφ, lintegral_map hφ (flag_meas v)]
  let T (j : Fin r) (G : Fin r → Ev d) : ℝ≥0∞ := if j ∈ S then (sine (wall G (u j) j) (G j))⁻¹ ^ s else 1
  have hT := chain_le (γ := stdGaussian (Ev d)) T (fun _ => 4 ^ d) (fun j G G' h => ?_) (fun j G => ?_) (fun j G => ?_) fun j => ENNReal.pow_ne_top (by simp)
  · have hle : ∀ᵐ G ∂(columns d r), ∏ j ∈ S, (ENNReal.ofReal √(1 - ⟪app (flag v G) (v j), u j⟫ ^ 2))⁻¹ ^ s ≤ (∏ j, (K j : ℝ≥0∞) ^ s) * ∏ j, T j G := by
      refine (columns_free (by omega)).mono fun G hG => ?_
      have hU := flag_frame hv hG
      have h1 (j) : (ENNReal.ofReal √(1 - ⟪app (flag v G) (v j), u j⟫ ^ 2))⁻¹ ≤ K j * (sine (wall G (u j) j) (G j))⁻¹ := by
        have h2 := flag_angle (v := v) hG (u j) j
        rw [off_line (hu j), app_norm hU, hv1, one_pow] at h2
        have h3 := ENNReal.ofReal_le_ofReal h2
        rw [ENNReal.ofReal_mul (norm_nonneg _)] at h3
        refine (ENNReal.inv_le_inv.mpr h3).trans ?_
        rw [ENNReal.mul_inv (Or.inl (by simpa using hc j)) (Or.inl ENNReal.ofReal_ne_top)]
        refine mul_le_mul_left ?_ _
        rw [ENNReal.ofReal, ← ENNReal.coe_inv (by simpa using hc j)]
        exact ENNReal.coe_le_coe.mpr (le_max_right _ _)
      have h4 (j) : (1:ℝ≥0∞) ≤ (K j : ℝ≥0∞) ^ s := one_le_pow₀ (by exact_mod_cast le_max_left _ _)
      have h5 := Finset.prod_ite_mem Finset.univ S fun j => (ENNReal.ofReal √(1 - ⟪app (flag v G) (v j), u j⟫ ^ 2))⁻¹ ^ s
      rw [Finset.univ_inter] at h5
      rw [← h5, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod' fun j _ => ?_
      by_cases hj : j ∈ S
      · simp only [T, if_pos hj]; rw [← mul_pow]; exact pow_le_pow_left₀ zero_le (h1 j) s
      · simp only [T, if_neg hj, mul_one]; exact h4 j
    refine (lintegral_mono_ae hle).trans ?_
    rw [lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun j _ => ENNReal.pow_ne_top ENNReal.coe_ne_top)]
    refine (mul_le_mul_right hT _).trans ?_
    rw [← Finset.prod_mul_distrib, ENNReal.ofNNReal_finsetProd, ← Finset.prod_pow]
    refine Finset.prod_le_prod' fun j _ => ?_
    rw [ENNReal.coe_mul, mul_pow, ENNReal.coe_ofNat]
    exact mul_le_mul_left (pow_le_pow_right₀ (by exact_mod_cast le_max_left _ _) (by omega)) _
  · simp only [T, wall, h j le_rfl, image_congr (f := G) (g := G') fun k (hk : k ∈ Iio j) => h k (le_of_lt hk)]
  · by_cases hj : j ∈ S
    · simp only [T, if_pos hj, wall_update, Function.update_self]
      exact (sine_meas _).inv.pow_const s
    · simp only [T, if_neg hj]; exact measurable_const
  · by_cases hj : j ∈ S
    · simp only [T, if_pos hj, wall_update, Function.update_self]
      have := sine_moment (wall G (u j) j) (wall_dim G (u j) j) (s := s) (by rw [hdim]; exact hd)
      rwa [hdim] at this
    · simp only [T, if_neg hj, lintegral_const, measure_univ, mul_one]
      exact one_le_pow₀ (by norm_num)
end Multi
#print axioms Multi.flag_invariant
#print axioms Multi.flag_small
