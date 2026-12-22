import Pursuit.ClockSupport
import Pursuit.ClockScalar
/-! The scalar positivity input for complex powers forces symmetric
positive semidefinite matrix overlaps. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Ordered
variable {ι : Type} [Fintype ι]

abbrev Vec (ι : Type) := ι → ℝ
abbrev Block (ι : Type) := Mat ι × ℝ

def quad (x : Vec ι) (A : Mat ι) : ℝ := x ⬝ᵥ A *ᵥ x

/-- Real and imaginary parts of (x+iy)* A (x+iy). -/
def form (x y : Vec ι) (A : Mat ι) : ℂ :=
  ⟨quad x A + quad y A,x ⬝ᵥ A *ᵥ y - y ⬝ᵥ A *ᵥ x⟩

def Powers (A : Mat ι) := ∀ x y : Vec ι, ∀ n : ℕ, 0 ≤ (form x y A ^ n).re

theorem Powers.psd {A : Mat ι} (h : Powers A) : 0 ≤ A := by
  classical
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    have e := (real_powers (h (Pi.single i 1) (Pi.single j 1))).2
    simp [form] at e
    simp [Matrix.conjTranspose_apply,sub_eq_zero.mp e]
  · intro x
    have e := (real_powers (h x 0)).1
    simpa [form,quad] using e

theorem powers_support [MeasurableSpace (Block ι)] {ν : Measure (Block ι)}
    (h : ∀ x y : Vec ι, ∀ n : ℕ, ∀ᵐ z ∂ν, 0 ≤ (form x y z.1 ^ n).re)
    {z : Block ι} (hz : z ∈ ν.support) : 0 ≤ z.1 := by
  apply Powers.psd
  intro x y n
  have c (x y : Vec ι) : Continuous (fun z : Block ι => x ⬝ᵥ z.1 *ᵥ y) :=
    continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)
  have b : Continuous (fun z : Block ι => form x y z.1) := by
    apply Continuous.congr
      ((Complex.continuous_ofReal.comp ((c x x).add (c y y))).add
        ((Complex.continuous_ofReal.comp ((c x y).sub (c y x))).mul (continuous_const (y:=Complex.I))))
    intro z
    exact Complex.re_add_im (form x y z.1)
  exact Measure.support_subset_of_isClosed
    (isClosed_le continuous_const (Complex.continuous_re.comp (b.pow n))) (h x y n) hz

theorem quad_le {A B : Mat ι} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ x, quad x A ≤ quad x B) : A ≤ B := by
  apply sub_nonneg.mp
  apply Matrix.nonneg_iff_posSemidef.mpr
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.nonneg_iff_posSemidef.mp hb).isHermitian.sub
      (Matrix.nonneg_iff_posSemidef.mp ha).isHermitian)
  intro x
  simpa [quad,sub_mulVec,dotProduct_sub] using sub_nonneg.mpr (h x)

end Projection.Clock
#print axioms Projection.Clock.Powers.psd
#print axioms Projection.Clock.powers_support
#print axioms Projection.Clock.quad_le
