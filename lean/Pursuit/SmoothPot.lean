import Pursuit.SceneTangent
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
/-! **Smooth approximation of a potential.** A bounded potential that is uniformly continuous in the
scores, uniformly over the marks, is uniformly close to one with three bounded derivatives. -/
open MeasureTheory Set Filter
open scoped Topology ContDiff Convolution
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {r : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The average of `f` with a weight. -/
def smear (k f : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) : ℝ := (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x

/-- The weights in use. -/
structure Weight (k : (Fin r → ℝ) → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ k
  short : HasCompactSupport k

/-- A partial derivative of a weight. -/
def slant (k : (Fin r → ℝ) → ℝ) (a : Fin r) (x : Fin r → ℝ) : ℝ := fderiv ℝ k x (Pi.single a 1)

variable {f k : (Fin r → ℝ) → ℝ} {B : ℝ}

theorem Weight.next (h : Weight k) (a : Fin r) : Weight (slant k a) :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, h.short.fderiv_apply (𝕜 := ℝ) _⟩

theorem Weight.int (h : Weight k) : Integrable k volume := h.smooth.continuous.integrable_of_hasCompactSupport h.short

theorem smear_eq (k f : (Fin r → ℝ) → ℝ) (x : Fin r → ℝ) : smear k f x = ∫ t, k t * f (x - t) := rfl

theorem smear_int (h : Weight k) (hf : Continuous f) (hB : ∀ x, |f x| ≤ B) (x : Fin r → ℝ) : Integrable (fun t => k t * f (x - t)) volume := by
  refine (h.int.abs.mul_const B).mono' (h.smooth.continuous.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

theorem smear_deriv (h : Weight k) (hf : Continuous f) (hB : ∀ x, |f x| ≤ B) (x : Fin r → ℝ) :
    HasFDerivAt (smear k f) (∑ a, smear (slant k a) f x • (ContinuousLinearMap.proj a : (Fin r → ℝ) →L[ℝ] ℝ)) x := by
  have h1 := h.short.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (h.smooth.of_le (by exact_mod_cast le_top)) (hf.locallyIntegrable (μ := volume)) x
  refine h1.congr_fderiv ?_
  have hc : Continuous (fderiv ℝ k) := h.smooth.continuous_fderiv (by simp)
  have hs : HasCompactSupport (fderiv ℝ k) := h.short.fderiv (𝕜 := ℝ)
  have hi : Integrable (fun t => (ContinuousLinearMap.precompL (Fin r → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (fderiv ℝ k t) (f (x - t))) volume :=
    HasCompactSupport.convolutionExists_left _ hs hc (hf.locallyIntegrable (μ := volume)) x
  ext v
  rw [convolution_def, ContinuousLinearMap.integral_apply hi]
  have e : ∀ t, ((ContinuousLinearMap.precompL (Fin r → ℝ) (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) (fderiv ℝ k t) (f (x - t))) v = ∑ a, v a * (slant k a t * f (x - t)) := fun t => by
    rw [ContinuousLinearMap.precompL_apply]
    have e1 : fderiv ℝ k t v = ∑ a, v a * slant k a t := by
      conv_lhs => rw [pi_eq_sum_univ' v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]; rfl
    change fderiv ℝ k t v * f (x - t) = _
    rw [e1, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun a _ => (smear_int (h.next a) hf hB x).const_mul _]
  simp only [integral_const_mul, ← smear_eq, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem smear_le (h : Weight k) (hB : ∀ x, |f x| ≤ B) (x : Fin r → ℝ) : |smear k f x| ≤ (∫ t, |k t|) * B := by
  have a : ∫ t, |k t| * B = (∫ t, |k t|) * B := integral_mul_const B _
  rw [smear_eq, ← a, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (h.int.abs.mul_const B) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB _) (abs_nonneg _)

/-- The average is measurable in the mark and the scores. -/
theorem smear_meas {F : Y → (Fin r → ℝ) → ℝ} (mF : Measurable (Function.uncurry F)) (h : Weight k) : Measurable (Function.uncurry fun y => smear k (F y)) := by
  have m : Measurable fun q : (Y × (Fin r → ℝ)) × (Fin r → ℝ) => k q.2 * F q.1.1 (q.1.2 - q.2) :=
    (h.smooth.continuous.measurable.comp measurable_snd).mul (mF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  exact (m.stronglyMeasurable.integral_prod_right (ν := volume)).measurable

/-- **Smooth approximation.** -/
theorem exists_smooth {F : Y → (Fin r → ℝ) → ℝ} (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (B0 : 0 ≤ B) (hF : ∀ δ > 0, ∃ η > 0, ∀ y x x', dist x x' < η → dist (F y x) (F y x') < δ)
    {δ : ℝ} (hδ : 0 < δ) : ∃ h : Pot Y (Fin r), Nonempty (Sharp h) ∧ ∀ y x, |h.f y x - F y x| ≤ δ := by
  obtain ⟨η, hη, near⟩ := hF δ hδ
  have hc (y : Y) : Continuous (F y) := (Metric.uniformContinuous_iff.mpr fun δ hδ => by
    obtain ⟨η, hη, h⟩ := hF δ hδ
    exact ⟨η, hη, fun {a b} hab => h y a b hab⟩).continuous
  let b : ContDiffBump (0 : Fin r → ℝ) := ⟨η / 2, η, by positivity, by linarith⟩
  set k := b.normed volume
  have h0 : Weight k := ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩
  have nn : ∀ k : (Fin r → ℝ) → ℝ, 0 ≤ (∫ t, |k t|) * B := fun k => mul_nonneg (integral_nonneg fun _ => abs_nonneg _) B0
  set C1 : ℝ := ∑ a, (∫ t, |slant k a t|) * B
  set C2 : ℝ := ∑ a, ∑ c, (∫ t, |slant (slant k a) c t|) * B
  set C3 : ℝ := ∑ a, ∑ c, ∑ e, (∫ t, |slant (slant (slant k a) c) e t|) * B
  have c1 : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => nn _
  have c2 : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _
  have b1 : ∀ a y x, |smear (slant k a) (F y) x| ≤ C1 := fun a y x =>
    (smear_le (h0.next a) (hB y) x).trans (Finset.single_le_sum (f := fun a => (∫ t, |slant k a t|) * B) (fun _ _ => nn _) (Finset.mem_univ a))
  have b2 : ∀ a c y x, |smear (slant (slant k a) c) (F y) x| ≤ C2 := fun a c y x =>
    (smear_le ((h0.next a).next c) (hB y) x).trans ((Finset.single_le_sum (f := fun c => (∫ t, |slant (slant k a) c t|) * B) (fun _ _ => nn _) (Finset.mem_univ c)).trans
      (Finset.single_le_sum (f := fun a => ∑ c, (∫ t, |slant (slant k a) c t|) * B) (fun _ _ => Finset.sum_nonneg fun _ _ => nn _) (Finset.mem_univ a)))
  have b3 : ∀ a c e y x, |smear (slant (slant (slant k a) c) e) (F y) x| ≤ C3 := fun a c e y x =>
    (smear_le (((h0.next a).next c).next e) (hB y) x).trans ((Finset.single_le_sum (f := fun e => (∫ t, |slant (slant (slant k a) c) e t|) * B) (fun _ _ => nn _) (Finset.mem_univ e)).trans
      ((Finset.single_le_sum (f := fun c => ∑ e, (∫ t, |slant (slant (slant k a) c) e t|) * B) (fun _ _ => Finset.sum_nonneg fun _ _ => nn _) (Finset.mem_univ c)).trans
        (Finset.single_le_sum (f := fun a => ∑ c, ∑ e, (∫ t, |slant (slant (slant k a) c) e t|) * B) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _) (Finset.mem_univ a))))
  let h : Pot Y (Fin r) :=
    { f := fun y => smear k (F y)
      f1 := fun a y => smear (slant k a) (F y)
      f2 := fun a c y => smear (slant (slant k a) c) (F y)
      f_meas := smear_meas mF h0
      f1_meas := fun a => smear_meas mF (h0.next a)
      f2_meas := fun a c => smear_meas mF ((h0.next a).next c)
      der1 := fun y x => smear_deriv h0 (hc y) (hB y) x
      der2 := fun a y x => smear_deriv (h0.next a) (hc y) (hB y) x
      b := (∫ t, |k t|) * B
      b0 := nn k
      f_le := fun y x => smear_le h0 (hB y) x
      L := C1 + C2
      L0 := by positivity
      f1_le := fun a y x => (b1 a y x).trans (le_add_of_nonneg_right c2)
      f2_le := fun a c y x => (b2 a c y x).trans (le_add_of_nonneg_left c1) }
  refine ⟨h, ⟨{ f3 := fun a c e y => smear (slant (slant (slant k a) c) e) (F y)
                f3_meas := fun a c e => smear_meas mF (((h0.next a).next c).next e)
                der3 := fun a c y x => smear_deriv ((h0.next a).next c) (hc y) (hB y) x
                K := C3
                K0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nn _
                f3_le := fun a c e y x => b3 a c e y x }⟩, fun y x => ?_⟩
  rw [← Real.dist_eq]
  exact b.dist_normed_convolution_le (hc y).aestronglyMeasurable fun z hz => (near y z x hz).le
end Projection.Gibbs
#print axioms Projection.Gibbs.exists_smooth
