import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalAverage
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! Jensen's inequality for the exponential, stated with extended nonnegative
integrals so that no integrability of the exponential is needed, and the
exponential moment of a linear functional of a standard Gaussian vector. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace Projection.Law

theorem jensen_exp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) :
    ENNReal.ofReal (Real.exp (∫ x, f x ∂μ)) ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  by_cases h : Integrable (fun x => Real.exp (f x)) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _) hf h)
  · have hm : AEStronglyMeasurable (fun x => Real.exp (f x)) μ :=
      Real.continuous_exp.comp_aestronglyMeasurable hf.1
    have : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ = ⊤ := by
      by_contra hne
      exact h ⟨hm, (hasFiniteIntegral_iff_ofReal
        (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).mpr (lt_top_iff_ne_top.mpr hne)⟩
    rw [this]; exact le_top

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem map_dual_stdGaussian (L : StrongDual ℝ E) :
    (stdGaussian E).map L = gaussianReal 0 (‖L‖ ^ 2).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]

theorem lintegral_exp_dual (L : StrongDual ℝ E) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (L y)) ∂(stdGaussian E) =
      ENNReal.ofReal (Real.exp (‖L‖ ^ 2 / 2)) := by
  have h : ∫⁻ y, ENNReal.ofReal (Real.exp (L y)) ∂(stdGaussian E) =
      ∫⁻ t, ENNReal.ofReal (Real.exp t) ∂(gaussianReal 0 (‖L‖ ^ 2).toNNReal) := by
    rw [← map_dual_stdGaussian, lintegral_map (by fun_prop) L.continuous.measurable]
  have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal) 1
  have hm := congrFun (mgf_id_gaussianReal (μ := 0) (v := (‖L‖ ^ 2).toNNReal)) 1
  simp only [one_mul] at hi
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg ‖L‖)] using hm

end Projection.Law
#print axioms Projection.Law.jensen_exp
#print axioms Projection.Law.lintegral_exp_dual
