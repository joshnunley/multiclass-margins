import Pursuit.Band
/-! **Bilinear forms with bounded vectors.** -/
open MeasureTheory Set Filter Matrix
open scoped Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered

section forms
variable {r : Type} [Fintype r]

/-- A bilinear form. -/
def bilin (z : r → ℝ) (P : Mat r) (z' : r → ℝ) : ℝ := ∑ α, ∑ β, z α * P α β * z' β

theorem bilin_add (z z' : r → ℝ) (P Q : Mat r) : bilin z (P + Q) z' = bilin z P z' + bilin z Q z' := by
  simp only [bilin, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem bilin_sub (z z' : r → ℝ) (P Q : Mat r) : bilin z (P - Q) z' = bilin z P z' - bilin z Q z' := by
  simp only [bilin, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem bilin_smul (z z' : r → ℝ) (a : ℝ) (P : Mat r) : bilin z (a • P) z' = a * bilin z P z' := by
  simp only [bilin, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- The sum of the entries of a matrix. -/
def size1 (P : Mat r) : ℝ := ∑ α, ∑ β, |P α β|

theorem size1_nonneg (P : Mat r) : 0 ≤ size1 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem bilin_le {z z' : r → ℝ} {R : ℝ} (hz : ∀ α, |z α| ≤ R) (hz' : ∀ α, |z' α| ≤ R) (P : Mat r) : |bilin z P z'| ≤ R ^ 2 * size1 P := by
  rw [bilin, size1, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [abs_mul, abs_mul]
  calc |z α| * |P α β| * |z' β| = (|z α| * |z' β|) * |P α β| := by ring
    _ ≤ (R * R) * |P α β| := mul_le_mul_of_nonneg_right (mul_le_mul (hz α) (hz' β) (abs_nonneg _) ((abs_nonneg _).trans (hz α))) (abs_nonneg _)
    _ = _ := by ring

theorem bilin_meas {A : Type} [MeasurableSpace A] {z z' : A → r → ℝ} (hz : ∀ α, Measurable fun a => z a α) (hz' : ∀ α, Measurable fun a => z' a α) {P : A → Mat r} (hP : ∀ α β, Measurable fun a => P a α β) :
    Measurable fun a => bilin (z a) (P a) (z' a) :=
  Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => ((hz α).mul (hP α β)).mul (hz' β)
end forms
end Projection.Gibbs
#print axioms Projection.Gibbs.bilin_le
#print axioms Projection.Gibbs.bilin_meas
