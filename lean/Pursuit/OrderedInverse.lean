import Pursuit.OrderedEquation
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

variable (h : Equation a q) (ha : IntegrableOn a (Ioc 0 1))
    (hq : IntegrableOn q (Ioc 0 1)) (hp : IntegrableOn (pair a q) (Ioc 0 1))

include h ha hq hp

/-- The ordered overlap equation already determines the inverse
at every s in [0,1). No matrix Stieltjes chain rule is needed. -/
theorem Equation.product (hs : s ∈ Ico (0:ℝ) 1) : B a q s * C q s = 1 := by
  have he := eq_sub_of_add_eq (h.integrated ha hq hp (Ico_subset_Icc_self hs))
  rw [C,Matrix.mul_sub,Matrix.mul_sub,mul_one,Matrix.mul_smul,h s hs,Matrix.mul_sub,
    mul_one,B,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,he,smul_sub,smul_sub,D]
  abel

theorem Equation.inverse (hs : s ∈ Ico (0 : ℝ) 1) : B a q s = (C q s)⁻¹ :=
  (Matrix.inv_eq_left_inv (h.product ha hq hp hs)).symm

theorem Equation.initial :
    q 0 = (B a q 0)⁻¹ * a 0 * (B a q 0)⁻¹ := by
  have hs : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl,zero_lt_one⟩
  have he : B a q 0 * q 0 = a 0 * C q 0 := by
    rw [h 0 hs,head,C]
    simp
  have hi := h.product ha hq hp hs
  rw [Matrix.inv_eq_right_inv hi,Matrix.mul_assoc,←he,←Matrix.mul_assoc,
    mul_eq_one_comm.mp hi,one_mul]

end Projection.Ordered
#print axioms Projection.Ordered.Equation.product
#print axioms Projection.Ordered.Equation.initial
