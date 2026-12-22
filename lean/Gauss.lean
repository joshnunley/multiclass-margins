import Pursuit.Control
import Pursuit.GaussConc
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Real.Pi.Bounds
/-! Facts on Gaussian vectors: a line can be split off, functions that grow along a
direction rarely take values in a short interval, and fresh noise is averaged by
conditional expectations. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (arc vel rotated_law law_prod)

section Line
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Replace the coordinate along `u` by a new number. -/
def onLine (u : E) (p : E × ℝ) : E := p.1 - ⟪u, p.1⟫ • u + p.2 • u

theorem onLine_cont (u : E) : Continuous (onLine u) := by unfold onLine; fun_prop

/-- The coordinate along a unit vector is independent of the rest. -/
theorem split_line {u : E} (hu : ‖u‖ = 1) :
    ((stdGaussian E).prod (gaussianReal 0 1)).map (onLine u) = stdGaussian E := by
  have hm := (onLine_cont u).measurable
  have : IsProbabilityMeasure (((stdGaussian E).prod (gaussianReal 0 1)).map (onLine u)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_stdGaussian]
  have e (p : E × ℝ) : Complex.exp ((⟪onLine u p, t⟫ : ℝ) * Complex.I) =
      Complex.exp ((⟪p.1, t - ⟪u, t⟫ • u⟫ : ℝ) * Complex.I) * Complex.exp (((⟪u, t⟫ : ℝ) : ℂ) * (p.2 : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    have : ⟪onLine u p, t⟫ = ⟪p.1, t - ⟪u, t⟫ • u⟫ + ⟪u, t⟫ * p.2 := by
      simp only [onLine, inner_add_left, inner_sub_left, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_comm u p.1]
      ring
    rw [this]; push_cast; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : E => Complex.exp ((⟪x, t - ⟪u, t⟫ • u⟫ : ℝ) * Complex.I))
    (fun y : ℝ => Complex.exp (((⟪u, t⟫ : ℝ) : ℂ) * (y : ℂ) * Complex.I)), ← charFun_apply, ← charFun_apply_real,
    charFun_stdGaussian, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  have h : ‖t - ⟪u, t⟫ • u‖ ^ 2 = ‖t‖ ^ 2 - ⟪u, t⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm]; ring
  have h' : ((‖t - ⟪u, t⟫ • u‖ : ℝ) : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 - ((⟪u, t⟫ : ℝ) : ℂ) ^ 2 := by exact_mod_cast h
  rw [h']; push_cast; ring

theorem gaussian_le_volume (A : Set ℝ) : gaussianReal 0 1 A ≤ volume A := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  have h : (volume.withDensity (gaussianPDF 0 1) : Measure ℝ) ≤ volume.withDensity 1 := by
    refine withDensity_mono (Eventually.of_forall fun x => ?_)
    rw [gaussianPDF, Pi.one_apply, ENNReal.ofReal_le_one, gaussianPDFReal]
    have h1 : 1 ≤ Real.sqrt (2 * Real.pi * ((1:ℝ≥0) : ℝ)) := by
      rw [Real.one_le_sqrt]; have := Real.pi_gt_three; norm_num; linarith
    have h2 : Real.exp (-(x - 0) ^ 2 / (2 * ((1:ℝ≥0) : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have := sq_nonneg (x - 0); norm_num; nlinarith)
    calc _ ≤ (1:ℝ) * 1 := mul_le_mul (inv_le_one_of_one_le₀ h1) h2 (Real.exp_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [withDensity_one] at h
  exact h A

/-- **A function that grows at least linearly along a direction is rarely small.** -/
theorem slab {F : E → ℝ} (hF : Measurable F) {u : E} (hu : u ≠ 0) {κ : ℝ} (hκ : 0 < κ)
    (hg : ∀ y, ∀ s : ℝ, 0 ≤ s → F y + κ * s ≤ F (y + s • u)) {ε : ℝ} (hε : 0 ≤ ε) :
    (stdGaussian E).real {y | |F y| ≤ ε} ≤ 2 * ε * ‖u‖ / κ := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set w : E := ‖u‖⁻¹ • u with hw
  have hw1 : ‖w‖ = 1 := by rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hA : MeasurableSet {y | |F y| ≤ ε} := measurableSet_le hF.abs measurable_const
  have hs (y : E) : gaussianReal 0 1 {x | |F (onLine w (y, x))| ≤ ε} ≤ ENNReal.ofReal (2 * ε * ‖u‖ / κ) := by
    refine (gaussian_le_volume _).trans ((Real.volume_le_diam _).trans ?_)
    refine Metric.ediam_le fun a ha b hb => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have key {a b : ℝ} (ha : |F (onLine w (y, a))| ≤ ε) (hb : |F (onLine w (y, b))| ≤ ε) (h : a ≤ b) : b - a ≤ 2 * ε * ‖u‖ / κ := by
      have h1 := hg (onLine w (y, a)) ((b - a) / ‖u‖) (div_nonneg (by linarith) hn.le)
      have h2 : onLine w (y, a) + ((b - a) / ‖u‖) • u = onLine w (y, b) := by
        have : ((b - a) / ‖u‖) • u = (b - a) • w := by rw [hw, smul_smul, div_eq_mul_inv]
        rw [this]; simp only [onLine, sub_smul]; abel
      rw [h2] at h1
      rw [abs_le] at ha hb
      rw [le_div_iff₀ hκ]
      have h3 : κ * ((b - a) / ‖u‖) ≤ 2 * ε := by linarith
      rw [← mul_div_assoc, div_le_iff₀ hn] at h3
      linarith
    rw [Real.dist_eq]
    rcases le_total a b with h | h
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact key ha hb h
    · rw [abs_of_nonneg (by linarith)]; exact key hb ha h
  have h1 : stdGaussian E {y | |F y| ≤ ε} ≤ ENNReal.ofReal (2 * ε * ‖u‖ / κ) := by
    conv_lhs => rw [← split_line hw1]
    rw [Measure.map_apply (onLine_cont w).measurable hA, Measure.prod_apply ((onLine_cont w).measurable hA)]
    calc _ ≤ ∫⁻ _ : E, ENNReal.ofReal (2 * ε * ‖u‖ / κ) ∂(stdGaussian E) := lintegral_mono fun y => hs y
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

theorem norm_pow_int (n : ℕ) : Integrable (fun x : E => ‖x‖ ^ n) (stdGaussian E) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := (IsGaussian.memLp_id (stdGaussian E) (n : ℝ≥0∞) (by simp)).integrable_norm_pow (by exact_mod_cast hn.ne')
    simpa using h

theorem id_int : Integrable (fun x : E => x) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) 1 (by simp)).integrable le_rfl

theorem inner_mean (a : E) : ∫ x, ⟪a, x⟫ ∂(stdGaussian E) = 0 := by
  rw [integral_inner id_int]
  have : ∫ x : E, x ∂(stdGaussian E) = 0 := integral_id_stdGaussian
  rw [this, inner_zero_right]

/-- Rotation of a pair of independent Gaussian vectors, for integrals. -/
theorem rotate_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × E → F}
    (hf : AEStronglyMeasurable f ((stdGaussian E).prod (stdGaussian E))) (θ : ℝ) :
    ∫ p, f (arc θ p, vel θ p) ∂((stdGaussian E).prod (stdGaussian E)) = ∫ p, f p ∂((stdGaussian E).prod (stdGaussian E)) := by
  have hm : Measurable fun p : E × E => (arc θ p, vel θ p) := by unfold arc vel; fun_prop
  conv_rhs => rw [← rotated_law θ]
  rw [integral_map hm.aemeasurable (by rwa [rotated_law])]
end Line

section Fresh
variable {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A E F : Type*} [MeasurableSpace A] [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Fresh noise may be averaged first, for integrable functions. -/
theorem fresh_int (hG : G ≤ mΩ) {Z : Ω → A} (hZ : Measurable[G] Z) {g : Ω → E} (hg : Measurable g)
    (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) {γ : Measure E} [IsProbabilityMeasure γ] (hl : μ.map g = γ)
    {Ψ : A × E → F} (hΨ : StronglyMeasurable Ψ) (hint : Integrable (fun ω => Ψ (Z ω, g ω)) μ) :
    ∫ ω, Ψ (Z ω, g ω) ∂μ = ∫ ω, ∫ x, Ψ (Z ω, x) ∂γ ∂μ ∧ Integrable (fun ω => ∫ x, Ψ (Z ω, x) ∂γ) μ := by
  have hZ' : Measurable Z := hZ.mono hG le_rfl
  have : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ'.aemeasurable
  have h0 : Integrable Ψ ((μ.map Z).prod γ) := by
    rw [← hl, ← law_prod hG hZ hg hi]
    exact (integrable_map_measure hΨ.aestronglyMeasurable (hZ'.prodMk hg).aemeasurable).mpr hint
  have h1 : ∫ p, Ψ p ∂(μ.map fun ω => (Z ω, g ω)) = ∫ ω, Ψ (Z ω, g ω) ∂μ :=
    integral_map (hZ'.prodMk hg).aemeasurable hΨ.aestronglyMeasurable
  have h2 : ∫ z, ∫ x, Ψ (z, x) ∂γ ∂(μ.map Z) = ∫ ω, ∫ x, Ψ (Z ω, x) ∂γ ∂μ :=
    integral_map (f := fun z => ∫ x, Ψ (z, x) ∂γ) hZ'.aemeasurable
      (hΨ.integral_prod_right' (ν := γ)).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · rw [← h1, ← h2, law_prod hG hZ hg hi, hl]
    exact integral_prod _ h0
  · exact (integrable_map_measure (hΨ.integral_prod_right' (ν := γ)).aestronglyMeasurable hZ'.aemeasurable).mp h0.integral_prod_left

/-- **The conditional mean averages the fresh noise.** -/
theorem cond_fresh [CompleteSpace F] (hG : G ≤ mΩ) {Z : Ω → A} (hZ : Measurable[G] Z) {g : Ω → E} (hg : Measurable g)
    (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) {γ : Measure E} [IsProbabilityMeasure γ] (hl : μ.map g = γ)
    {Ψ : A × E → F} (hΨ : StronglyMeasurable Ψ) (hint : Integrable (fun ω => Ψ (Z ω, g ω)) μ) :
    μ[fun ω => Ψ (Z ω, g ω) | G] =ᵐ[μ] fun ω => ∫ x, Ψ (Z ω, x) ∂γ := by
  have hm : StronglyMeasurable[G] fun ω => ∫ x, Ψ (Z ω, x) ∂γ :=
    (hΨ.integral_prod_right' (ν := γ)).comp_measurable hZ
  have h0 := (fresh_int hG hZ hg hi hl hΨ hint).2
  refine (ae_eq_condExp_of_forall_setIntegral_eq hG hint (fun s _ _ => h0.integrableOn) (fun s hs _ => ?_) hm.aestronglyMeasurable).symm
  have hs' : MeasurableSet s := hG s hs
  have hZ2 : Measurable[G] fun ω => (Z ω, s.indicator (fun _ => (1:ℝ)) ω) :=
    hZ.prodMk ((@measurable_const _ _ _ G (1:ℝ)).indicator hs)
  have hΨ2 : StronglyMeasurable fun p : (A × ℝ) × E => p.1.2 • Ψ (p.1.1, p.2) :=
    (measurable_snd.comp measurable_fst).stronglyMeasurable.smul
      (hΨ.comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have e1 : (fun ω => s.indicator (fun _ => (1:ℝ)) ω • Ψ (Z ω, g ω)) = s.indicator fun ω => Ψ (Z ω, g ω) := by
    funext ω; by_cases h : ω ∈ s <;> simp [h]
  have h2 := (fresh_int hG hZ2 hg hi hl hΨ2 (by simp only; rw [e1]; exact hint.indicator hs')).1
  simp only at h2
  rw [e1, integral_indicator hs'] at h2
  rw [h2, ← integral_indicator hs']
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  by_cases h : ω ∈ s <;> simp [h]
end Fresh
end Multi
#print axioms Multi.split_line
#print axioms Multi.slab
#print axioms Multi.cond_fresh
