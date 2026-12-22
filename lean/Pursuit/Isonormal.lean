import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! Centered Gaussian variables indexed by a Hilbert space, with covariance the inner product. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

section Char
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem l1_le_l2 (f : Lp ℝ 2 P) : ∫ ω, ‖f ω‖ ∂P ≤ ‖f‖ := by
  have hf := Lp.aestronglyMeasurable f
  rw [integral_norm_eq_lintegral_enorm hf, ← eLpNorm_one_eq_lintegral_enorm, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_le_eLpNorm_of_exponent_le one_le_two hf)

/-- The characteristic function of a square integrable variable. -/
def chi (f : Lp ℝ 2 P) (t : ℝ) : ℂ := ∫ ω, Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ)) ∂P

theorem chi_int (f : Lp ℝ 2 P) (t : ℝ) : Integrable (fun ω => Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ))) P := by
  refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun ω => ?_)
  · have h1 : Continuous fun x : ℝ => Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) := by fun_prop
    exact h1.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)
  · rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem chi_lip (f g : Lp ℝ 2 P) (t : ℝ) : ‖chi f t - chi g t‖ ≤ |t| * ‖f - g‖ := by
  rw [chi, chi, ← integral_sub (chi_int f t) (chi_int g t)]
  have h1 : Integrable (fun ω => |t| * ‖(f - g) ω‖) P := ((L2.integrable_inner (𝕜 := ℝ) (f - g) (f - g)).aestronglyMeasurable |> fun _ =>
    ((Lp.memLp (f - g)).integrable one_le_two).norm).const_mul _
  refine (norm_integral_le_of_norm_le h1 ?_).trans ?_
  · filter_upwards [Lp.coeFn_sub f g] with ω hω
    rw [hω, Pi.sub_apply]
    have e : Complex.exp (Complex.I * ((t * f ω : ℝ) : ℂ)) - Complex.exp (Complex.I * ((t * g ω : ℝ) : ℂ)) =
        Complex.exp (((t * g ω : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((t * (f ω - g ω) : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, ← Complex.exp_add, mul_one, mul_comm ((t * g ω : ℝ) : ℂ) Complex.I]
      congr 2
      push_cast; ring
    rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (l1_le_l2 _) (abs_nonneg t)

theorem chi_continuous (t : ℝ) : Continuous fun f : Lp ℝ 2 P => chi f t := by
  refine LipschitzWith.continuous (K := ⟨|t|, abs_nonneg t⟩) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [dist_eq_norm, dist_eq_norm]; exact chi_lip f g t
end Char

section Build
variable {ι : Type*}

/-- Independent standard Gaussians. -/
def noise (ι : Type*) : Measure (ι → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1
instance : IsProbabilityMeasure (noise ι) := by unfold noise; infer_instance

theorem noise_eval (i : ι) : MeasurePreserving (fun ω : ι → ℝ => ω i) (noise ι) (gaussianReal 0 1) :=
  measurePreserving_eval_infinitePi _ i

theorem noise_memLp (i : ι) : MemLp (fun ω : ι → ℝ => ω i) 2 (noise ι) :=
  (memLp_id_gaussianReal' 2 (by simp)).comp_measurePreserving (noise_eval i)

/-- A coordinate. -/
def coord (i : ι) : Lp ℝ 2 (noise ι) := (noise_memLp i).toLp _

theorem noise_indep : iIndepFun (fun (i : ι) (ω : ι → ℝ) => ω i) (noise ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => gaussianReal 0 1) (X := fun _ x => x) fun _ => measurable_id

theorem noise_mean (i : ι) : ∫ ω, ω i ∂(noise ι) = 0 := by
  have h := (noise_eval i).map_eq
  have h1 : ∫ ω, ω i ∂(noise ι) = ∫ x, x ∂((noise ι).map fun ω => ω i) := (integral_map (f := fun x : ℝ => x) (noise_eval i).measurable.aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [h1, h, integral_id_gaussianReal]

theorem coord_inner (i j : ι) : ⟪coord i, coord j⟫ = ∫ ω, ω i * ω j ∂(noise ι) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(noise_memLp i).coeFn_toLp, (noise_memLp j).coeFn_toLp] with ω h1 h2
  rw [coord, coord, h1, h2, real_inner_eq_mul_inner_one_right_aux]
  where real_inner_eq_mul_inner_one_right_aux {a b : ℝ} : ⟪a, b⟫ = a * b := by simp [mul_comm]

theorem coord_orthonormal : Orthonormal ℝ (coord : ι → Lp ℝ 2 (noise ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [coord_inner]
  split_ifs with h
  · subst h
    have h1 : ∫ ω, ω i * ω i ∂(noise ι) = ∫ x, x * x ∂((noise ι).map fun ω => ω i) :=
      (integral_map (f := fun x : ℝ => x * x) (noise_eval i).measurable.aemeasurable (continuous_id.mul continuous_id).aestronglyMeasurable).symm
    rw [h1, (noise_eval i).map_eq]
    have h2 := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (memLp_id_gaussianReal' 2 (by simp))] at h2
    simp only [id_eq, integral_id_gaussianReal, Pi.pow_apply] at h2
    simpa [pow_two] using h2
  · have h1 := (noise_indep.indepFun h).integral_fun_mul_eq_mul_integral (noise_memLp i).aestronglyMeasurable (noise_memLp j).aestronglyMeasurable
    rw [h1, noise_mean, zero_mul]

theorem chi_sum (s : Finset ι) (c : ι → ℝ) (t : ℝ) :
    chi (∑ i ∈ s, c i • coord i) t = Complex.exp (-((t ^ 2 * (∑ i ∈ s, c i ^ 2) / 2 : ℝ) : ℂ)) := by
  have h1 : (∑ i ∈ s, c i • coord i : Lp ℝ 2 (noise ι)) =ᵐ[noise ι] fun ω => ∑ i ∈ s, c i * ω i := by
    have h2 : ∀ i ∈ s, (c i • coord i : Lp ℝ 2 (noise ι)) =ᵐ[noise ι] fun ω => c i * ω i := fun i _ => by
      filter_upwards [Lp.coeFn_smul (c i) (coord i), (noise_memLp i).coeFn_toLp] with ω h3 h4
      rw [h3, Pi.smul_apply, coord, h4, smul_eq_mul]
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have h5 := (ae_ball_iff s.countable_toSet).mpr h2
    filter_upwards [h5] with ω h6
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl h6
  have hcm (i : ι) : Measurable fun ω : ι → ℝ => c i * ω i := (measurable_const_mul (c i)).comp (measurable_pi_apply i)
  have h2 : chi (∑ i ∈ s, c i • coord i) t = charFun ((noise ι).map fun ω => ∑ i ∈ s, c i * ω i) t := by
    have hm : Measurable fun ω : ι → ℝ => ∑ i ∈ s, c i * ω i := Finset.measurable_sum _ fun i _ => hcm i
    rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), chi]
    refine integral_congr_ae ?_
    filter_upwards [h1] with ω hω
    rw [hω, mul_comm Complex.I]
    simp
  have h3 : iIndepFun (fun (i : ι) (ω : ι → ℝ) => c i * ω i) (noise ι) :=
    noise_indep.comp (fun i x => c i * x) fun i => measurable_const_mul (c i)
  rw [h2, (h3.restrict s).charFun_map_fun_finsetSum_eq_prod fun i _ => (hcm i).aemeasurable]
  have h4 (i : ι) : charFun ((noise ι).map fun ω => c i * ω i) t = Complex.exp (-((t ^ 2 * c i ^ 2 / 2 : ℝ) : ℂ)) := by
    have h5 : (noise ι).map (fun ω => c i * ω i) = (gaussianReal 0 1).map (c i * ·) := by
      rw [← (noise_eval i).map_eq, Measure.map_map (measurable_const_mul _) (noise_eval i).measurable]; rfl
    rw [h5, gaussianReal_map_const_mul, charFun_gaussianReal]
    congr 1
    simp
    ring
  rw [Finset.prod_apply]
  refine (Finset.prod_congr rfl fun i _ => h4 i).trans ?_
  rw [← Complex.exp_sum]
  congr 1
  rw [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]
end Build

/-- **Gaussian variables indexed by a Hilbert space.** -/
theorem isonormal (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 P),
      ∀ h t, chi (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  let V := (coord_orthonormal (ι := w)).orthogonalFamily
  let Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 (noise w) := V.linearIsometry.comp b.repr.toLinearIsometry
  have hb (i : w) : Ψ (b i) = coord i := by
    show V.linearIsometry (b.repr (b i)) = _
    rw [b.repr_self, V.linearIsometry_apply_single]
    simp
  refine ⟨w → ℝ, inferInstance, noise w, inferInstance, Ψ, fun h t => ?_⟩
  have h1 := b.hasSum_repr h
  have h2 : Tendsto (fun s : Finset w => chi (Ψ (∑ i ∈ s, b.repr h i • b i)) t) atTop (𝓝 (chi (Ψ h) t)) :=
    (((chi_continuous t).comp Ψ.continuous).tendsto h).comp h1
  have h3 : Tendsto (fun s : Finset w => Complex.exp (-((t ^ 2 * ‖∑ i ∈ s, b.repr h i • b i‖ ^ 2 / 2 : ℝ) : ℂ))) atTop
      (𝓝 (Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))) := by
    have hc : Continuous fun x : H => Complex.exp (-((t ^ 2 * ‖x‖ ^ 2 / 2 : ℝ) : ℂ)) := by fun_prop
    exact (hc.tendsto h).comp h1
  refine tendsto_nhds_unique h2 (h3.congr fun s => ?_)
  have e : ‖∑ i ∈ s, b.repr h i • b i‖ ^ 2 = ∑ i ∈ s, b.repr h i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun i _ => by simp [pow_two]
  rw [e, map_sum, ← chi_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hb]

section Process
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (Ψ : H →ₗᵢ[ℝ] Lp ℝ 2 P)

open Classical in
/-- A measurable choice of the variables, equal to zero at zero. -/
def pickv (h : H) : Ω → ℝ := if h = 0 then 0 else Ψ h

theorem pickv_zero : pickv Ψ 0 = 0 := if_pos rfl
theorem pickv_meas (h : H) : Measurable (pickv Ψ h) := by
  unfold pickv; split_ifs
  · exact measurable_zero
  · exact (Lp.stronglyMeasurable _).measurable
theorem pickv_ae (h : H) : pickv Ψ h =ᵐ[P] Ψ h := by
  unfold pickv; split_ifs with h0
  · rw [h0, map_zero]; exact (Lp.coeFn_zero _ _ _).symm
  · rfl
theorem pickv_memLp (h : H) : MemLp (pickv Ψ h) 2 P := (memLp_congr_ae (pickv_ae Ψ h)).mpr (Lp.memLp _)

theorem pickv_sub (g h : H) : (fun ω => pickv Ψ g ω - pickv Ψ h ω) =ᵐ[P] pickv Ψ (g - h) := by
  have h1 := pickv_ae Ψ (g - h)
  rw [map_sub] at h1
  filter_upwards [h1, pickv_ae Ψ g, pickv_ae Ψ h, Lp.coeFn_sub (Ψ g) (Ψ h)] with ω a1 a2 a3 a4
  rw [a1, a2, a3, a4, Pi.sub_apply]

theorem pickv_sum {J : Type*} (s : Finset J) (c : J → ℝ) (h : J → H) :
    (fun ω => ∑ j ∈ s, c j * pickv Ψ (h j) ω) =ᵐ[P] pickv Ψ (∑ j ∈ s, c j • h j) := by
  have h1 := pickv_ae Ψ (∑ j ∈ s, c j • h j)
  rw [map_sum] at h1
  have h2 : ∀ j ∈ s, (Ψ (c j • h j)) =ᵐ[P] fun ω => c j * pickv Ψ (h j) ω := fun j _ => by
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c j) (Ψ (h j)), pickv_ae Ψ (h j)] with ω a1 a2
    rw [a1, a2, Pi.smul_apply, smul_eq_mul]
  filter_upwards [h1, Lp.coeFn_finsetSum s fun j => Ψ (c j • h j), (ae_ball_iff s.countable_toSet).mpr h2] with ω a1 a2 a3
  rw [a1, a2, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => (a3 j hj).symm

variable {Ψ} (hΨ : ∀ h t, chi (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))
include hΨ

theorem pickv_char (h : H) (t : ℝ) : ∫ ω, Complex.exp (((t * pickv Ψ h ω : ℝ) : ℂ) * Complex.I) ∂P = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [← hΨ, chi]
  refine integral_congr_ae ?_
  filter_upwards [pickv_ae Ψ h] with ω hω
  rw [hω, mul_comm]

theorem pickv_law (h : H) : P.map (pickv Ψ h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  have := Measure.isProbabilityMeasure_map (μ := P) (pickv_meas Ψ h).aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map (pickv_meas Ψ h).aemeasurable (by fun_prop), charFun_gaussianReal]
  have h1 := pickv_char hΨ h t
  have e (ω : Ω) : ((⟪pickv Ψ h ω, t⟫ : ℝ) : ℂ) = ((t * pickv Ψ h ω : ℝ) : ℂ) := by simp
  simp_rw [e]
  rw [h1]
  congr 1
  push_cast
  simp
  ring

theorem pickv_mean (h : H) : ∫ ω, pickv Ψ h ω ∂P = 0 := by
  have h1 : ∫ ω, pickv Ψ h ω ∂P = ∫ x, x ∂(P.map (pickv Ψ h)) := (integral_map (f := fun x : ℝ => x) (pickv_meas Ψ h).aemeasurable continuous_id.aestronglyMeasurable).symm
  rw [h1, pickv_law hΨ, integral_id_gaussianReal]

theorem pickv_cov (g h : H) : cov[pickv Ψ g, pickv Ψ h; P] = ⟪g, h⟫ := by
  rw [covariance_eq_sub (pickv_memLp Ψ g) (pickv_memLp Ψ h), pickv_mean hΨ, zero_mul, sub_zero, ← Ψ.inner_map_map, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [pickv_ae Ψ g, pickv_ae Ψ h] with ω a1 a2
  rw [Pi.mul_apply, a1, a2]; simp [mul_comm]

theorem pickv_gaussian : IsGaussianProcess (pickv Ψ) P where
  hasGaussianLaw I := by
    classical
    have hm : Measurable fun ω => I.restrict (pickv Ψ · ω) := measurable_pi_iff.mpr fun i => pickv_meas Ψ i
    refine ⟨isGaussian_of_map_eq_gaussianReal fun L => ⟨0, ‖∑ i : I, L (Pi.single i 1) • (i : H)‖₊ ^ 2, ?_⟩⟩
    rw [Measure.map_map L.continuous.measurable hm, ← pickv_law hΨ]
    refine Measure.map_congr ?_
    filter_upwards [pickv_sum Ψ Finset.univ (fun i : I => L (Pi.single i 1)) fun i => (i : H)] with ω hω
    rw [← hω, Function.comp_apply]
    have e : (I.restrict (pickv Ψ · ω) : I → ℝ) = ∑ i : I, pickv Ψ (i : H) ω • (Pi.single i 1 : I → ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [e, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- Families of variables with orthogonal indices are independent. -/
theorem pickv_indep {A B : Type*} (a : A → H) (b : B → H) (h : ∀ i j, ⟪a i, b j⟫ = 0) :
    IndepFun (fun ω i => pickv Ψ (a i) ω) (fun ω j => pickv Ψ (b j) ω) P := by
  refine IsGaussianProcess.indepFun_of_covariance_eq_zero (X := fun i => pickv Ψ (a i)) (Y := fun j => pickv Ψ (b j)) ?_
    (fun i => (pickv_meas Ψ _).aemeasurable) (fun j => (pickv_meas Ψ _).aemeasurable) fun i j => by rw [pickv_cov hΨ, h]
  have h1 := (pickv_gaussian hΨ).comp_right (Sum.elim a b)
  have e : pickv Ψ ∘ Sum.elim a b = Sum.elim (fun i => pickv Ψ (a i)) fun j => pickv Ψ (b j) := by
    funext x; cases x <;> rfl
  rwa [e] at h1
end Process
end Projection.Law
#print axioms Projection.Law.isonormal
#print axioms Projection.Law.pickv_indep
