import Pursuit.FrameHaar
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Exact finite-size identity before averaging over disorder and
the other replicas, written in coordinates normalized to UᵀU = I. -/
open Matrix MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Rotation
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
  {D E : Matrix n r ℝ → Matrix n r ℝ →L[ℝ] ℝ}
  {f H : Matrix n r ℝ → ℝ}
theorem sum_inf (D : Matrix n r ℝ → Matrix n r ℝ →L[ℝ] ℝ)
    (f : Matrix n r ℝ → ℝ) (V U : Matrix n r ℝ) (hu : Uᵀ * U = 1) :
    (∑ i, ∑ j, infinitesimal D f V i j U) = D U (horizontal U V) -
    ((Fintype.card n:ℝ)-Fintype.card r) * (Uᵀ * V).trace * f U := by
  have a := congrArg (D U) (span U V hu)
  simp only [map_sum,map_smul,smul_eq_mul] at a
  simp only [infinitesimal,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [divergence U V hu,a]
  ring

variable [MeasurableSpace (Matrix n r ℝ)] [BorelSpace (Matrix n r ℝ)]
  {μ : Measure (Matrix n r ℝ)} [IsProbabilityMeasure μ]

theorem Invariant.horizontal_zero (m : Invariant μ)
    (hf : ∀ U, HasFDerivAt f (D U) U) (hd : Continuous D) (V : Matrix n r ℝ) :
    (∫ U, D U (horizontal U V) -
      ((Fintype.card n:ℝ)-Fintype.card r) * (Uᵀ * V).trace * f U ∂μ) = 0 := by
  have a (i j) := m.int (cont (continuous_iff_continuousAt.mpr
    (fun U => (hf U).continuousAt)) hd V i j).2
  have e : (∫ U, ∑ i, ∑ j, infinitesimal D f V i j U ∂μ) = 0 := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => a i j]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => a i j]
    exact Finset.sum_eq_zero fun j _ => m.inf hf hd V i j
  exact (integral_congr_ae (m.frame.mono fun U h => (sum_inf D f V U h).symm)).trans e

theorem Invariant.gibbs (m : Invariant μ)
    (hf : ∀ U, HasFDerivAt f (D U) U) (hd : Continuous D)
    (he : ∀ U, HasFDerivAt H (E U) U) (hc : Continuous E) (V : Matrix n r ℝ) :
    (∫ U, Real.exp (H U) * (D U (horizontal U V) +
      f U * (E U (horizontal U V) -
      ((Fintype.card n:ℝ)-Fintype.card r) * (Uᵀ * V).trace)) ∂μ) = 0 := by
  have a : Continuous f := continuous_iff_continuousAt.mpr (fun U => (hf U).continuousAt)
  have b : Continuous H := continuous_iff_continuousAt.mpr (fun U => (he U).continuousAt)
  refine Eq.trans (integral_congr_ae ?_) (m.horizontal_zero
    (fun U => (hf U).mul (he U).exp) ?_ V)
  · filter_upwards with U
    simp only [Pi.mul_apply,_root_.add_apply,_root_.smul_apply,
      smul_eq_mul]
    ring
  · exact (a.smul ((Real.continuous_exp.comp b).smul hc)).add ((Real.continuous_exp.comp b).smul hd)

end Projection.Rotation
#print axioms Projection.Rotation.sum_inf
#print axioms Projection.Rotation.Invariant.horizontal_zero
#print axioms Projection.Rotation.Invariant.gibbs
