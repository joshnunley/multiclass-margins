import Pursuit.GaussianTest
/-! Centered rectangular Gaussian inputs, including rank-deficient factors. -/
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section
namespace Projection.Replica
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

def applyMatrix (M : Matrix ι J ℝ) : Vec J →L[ℝ] Vec ι :=
  ((Matrix.toEuclideanLin (𝕜:=ℝ) M)).toContinuousLinearMap

omit [DecidableEq ι] in
theorem matrix_action (M : Matrix ι J ℝ) (x : Vec J) :
    (applyMatrix M x).ofLp = M *ᵥ x.ofLp := rfl

theorem matrix_adjoint (M : Matrix ι J ℝ) (x : Vec ι) :
    ContinuousLinearMap.adjoint (applyMatrix M) x = applyMatrix Mᵀ x := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left,EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct,matrix_action,matrix_action,
    mulVec_transpose,star_trivial,star_trivial,dotProduct_comm _ x.ofLp,
    dotProduct_mulVec,dotProduct_comm y.ofLp]

theorem gaussian_linear (M : Matrix ι J ℝ) {S : Matrix ι ι ℝ}
    (hg : M * Mᵀ = S) :
    MeasurePreserving (applyMatrix M) (stdGaussian (Vec J)) (multivariateGaussian 0 S) := by
  have hs : S.PosSemidef := by
    rw [← hg]
    simpa using posSemidef_self_mul_conjTranspose M
  refine ⟨(applyMatrix M).measurable,IsGaussian.ext ?_ ?_⟩
  · rw [integral_id_multivariateGaussian',integral_map (applyMatrix M).measurable.aemeasurable
      measurable_id.aestronglyMeasurable]
    change (∫ z, applyMatrix M z ∂stdGaussian (Vec J)) = 0
    rw [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id,
      integral_id_stdGaussian,map_zero]
  · apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    rw [covarianceBilin_map IsGaussian.memLp_two_id,covarianceBilin_stdGaussian,
      innerSL_apply_apply,ContinuousLinearMap.adjoint_inner_left,matrix_adjoint,
      covarianceBilin_multivariateGaussian hs,← hg,← mulVec_mulVec]
    have h : applyMatrix M (applyMatrix Mᵀ y) =
        (toEuclideanCLM (𝕜:=ℝ) (n:=ι) (M * Mᵀ)) y := by
      apply WithLp.ofLp_injective
      rw [matrix_action,matrix_action,mulVec_mulVec]
      rfl
    rw [h,inner_toEuclideanCLM,mulVec_mulVec]

namespace Channel
variable {c : Channel} {Y : Type} [MeasurableSpace Y] {ν : Measure Y}

/-- A standard independent draw of the fresh marks and linear Gaussian
coordinates realizes the prescribed joint channel law. -/
theorem realize (x : c.K) (M : Matrix c.ι J ℝ) (hg : M * Mᵀ = c.S x)
    {draw : Y → c.Θ × Vec J}
    (hd : MeasurePreserving draw ν (c.marks.prod (stdGaussian (Vec J)))) :
    MeasurePreserving (fun y => ((draw y).1,applyMatrix M (draw y).2)) ν (c.law x) :=
  ((MeasurePreserving.id c.marks).prod (gaussian_linear M hg)).comp hd

end Channel
end Projection.Replica
#print axioms Projection.Replica.matrix_adjoint
#print axioms Projection.Replica.gaussian_linear
#print axioms Projection.Replica.Channel.realize
