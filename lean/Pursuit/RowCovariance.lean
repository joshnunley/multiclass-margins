import Pursuit.LinearGaussian
import Mathlib.Tactic.Ring
/-! Gaussian block structure for the interpolated observations. Frames U
are stored transposed. W holds the shared tree coefficients and D the
terminal factor. Even repeated leaves have distinct terminal coordinates. -/
noncomputable section
namespace Projection.Replica
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace Inputs
variable {B I R N A V : Type} [DecidableEq B] [DecidableEq I] [DecidableEq R]
  [Fintype B] [Fintype I] [Fintype N] [Fintype A] [Fintype V]

def localRow (t n : ℝ) (U : I → Matrix R N ℝ) (W : I → Matrix R A ℝ)
    (D : Matrix R V ℝ) : Matrix (I × R) (N ⊕ A ⊕ (I × V)) ℝ :=
  Matrix.of fun x z => match z with
    | .inl i => √(t/n) * U x.1 x.2 i
    | .inr (.inl a) => √(1-t) * W x.1 x.2 a
    | .inr (.inr v) => if x.1 = v.1 then √(1-t) * D x.2 v.2 else 0

def independent {P Q : Type} (B : Type) [DecidableEq B] (M : Matrix P Q ℝ) :
    Matrix (B × P) (B × Q) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then M x.2 y.2 else 0

theorem independent_gram {P Q : Type} [Fintype Q] (M : Matrix P Q ℝ) :
    independent B M * (independent B M)ᵀ = independent B (M * Mᵀ) := by
  ext ⟨b,p⟩ ⟨b',p'⟩
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Fintype.sum_prod_type,
    independent,Matrix.of_apply]
  by_cases h : b = b'
  · subst b'
    simp [ite_mul,mul_ite]
  · simp [ite_mul,mul_ite,h]

omit [DecidableEq B] [DecidableEq R] [Fintype B] in
theorem local_gram {t n : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : 0 < n)
    (U : I → Matrix R N ℝ) (W : I → Matrix R A ℝ) (D : Matrix R V ℝ)
    (j k : I) (r s : R) :
    (localRow t n U W D * (localRow t n U W D)ᵀ) (j,r) (k,s) =
      t / n * (U j * (U k)ᵀ) r s + (1-t) * (W j * (W k)ᵀ) r s +
      if j = k then (1-t) * (D * Dᵀ) r s else 0 := by
  have sc (a : ℝ) (ha : 0 ≤ a) (x y : ℝ) :
      √a * x * (√a * y) = a * (x * y) := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt ha]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,localRow,Matrix.of_apply,
    Fintype.sum_sum_type,Fintype.sum_prod_type,sc _ (div_nonneg ht hn.le),
    sc _ (sub_nonneg.mpr ht'),← Finset.mul_sum,add_assoc]
  by_cases h : j = k
  · subst k
    simp [ite_mul,mul_ite,sc _ (sub_nonneg.mpr ht'),← Finset.mul_sum]
  · simp [ite_mul,mul_ite,h]

def covariance (t : ℝ) (Rjk Qjk : I → I → Matrix R R ℝ) : Matrix (I × R) (I × R) ℝ :=
  Matrix.of fun x y => if x.1 = y.1 then (1 : Matrix R R ℝ) x.2 y.2 else
    t * Rjk x.1 y.1 x.2 y.2 + (1-t) * Qjk x.1 y.1 x.2 y.2

omit [DecidableEq B] [Fintype B] in
theorem exact_frame {t n : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : 0 < n)
    (U : I → Matrix R N ℝ) (W : I → Matrix R A ℝ) (D : Matrix R V ℝ)
    (hU : ∀ j, U j * (U j)ᵀ = n • (1 : Matrix R R ℝ))
    (hW : ∀ j, W j * (W j)ᵀ + D * Dᵀ = 1) :
    localRow t n U W D * (localRow t n U W D)ᵀ =
      covariance t (fun j k => n⁻¹ • (U j * (U k)ᵀ)) (fun j k => W j * (W k)ᵀ) := by
  ext ⟨j,r⟩ ⟨k,s⟩
  rw [local_gram ht ht' hn]
  simp only [covariance,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl,if_pos rfl,hU,Matrix.smul_apply,smul_eq_mul,
      add_assoc,← mul_add,← Matrix.add_apply,hW,← mul_assoc,div_mul_cancel₀ _ hn.ne']
    ring
  · rw [if_neg h,if_neg h,add_zero,div_eq_mul_inv,mul_assoc]

theorem all_rows {t n : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : 0 < n)
    (U : I → Matrix R N ℝ) (W : I → Matrix R A ℝ) (D : Matrix R V ℝ)
    (hU : ∀ j, U j * (U j)ᵀ = n • (1 : Matrix R R ℝ))
    (hW : ∀ j, W j * (W j)ᵀ + D * Dᵀ = 1) :
    independent B (localRow t n U W D) * (independent B (localRow t n U W D))ᵀ =
      independent B (covariance t (fun j k => n⁻¹ • (U j * (U k)ᵀ))
        (fun j k => W j * (W k)ᵀ)) := by
  rw [independent_gram,exact_frame ht ht' hn _ _ _ hU hW]

end Inputs
end Projection.Replica
#print axioms Projection.Replica.Inputs.independent_gram
#print axioms Projection.Replica.Inputs.local_gram
#print axioms Projection.Replica.Inputs.exact_frame
#print axioms Projection.Replica.Inputs.all_rows
