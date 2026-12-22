import Pursuit.ClockMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Topology.Instances.Rat
/-! Positive scalar kernels made from an array of matrix overlaps: real parts of powers of the
complex quadratic forms. The array of blocks is assumed positive only in the real sense. -/
open Matrix Set Filter
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
noncomputable section
namespace Projection.Clock.Bulk
open Projection.Ordered
variable {ι : Type} [Fintype ι]

/-- A table of numbers is positive semidefinite. -/
def Pos (y : ℕ → ℕ → ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j

theorem Pos.add {y z : ℕ → ℕ → ℝ} (h : Pos y) (k : Pos z) : Pos fun i j => y i j + z i j := by
  intro n x
  simp_rw [mul_add, Finset.sum_add_distrib]
  exact add_nonneg (h n x) (k n x)

theorem Pos.scale {y : ℕ → ℕ → ℝ} (h : Pos y) {c : ℝ} (hc : 0 ≤ c) : Pos fun i j => c * y i j := by
  intro n x
  have e : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * (c * y i j) =
      c * ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e]; exact mul_nonneg hc (h n x)

theorem Pos.sum {κ : Type} (s : Finset κ) {y : κ → ℕ → ℕ → ℝ} (h : ∀ k ∈ s, Pos (y k)) : Pos fun i j => ∑ k ∈ s, y k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n x; simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

/-- A table of blocks is symmetric and positive semidefinite. -/
structure Frame (A : ℕ → ℕ → Mat ι) : Prop where
  flip : ∀ i j, A j i = (A i j)ᵀ
  pos : ∀ (n : ℕ) (v : ℕ → Vec ι), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, v i ⬝ᵥ A i j *ᵥ v j

variable {A : ℕ → ℕ → Mat ι}

theorem quad_flip (x : Vec ι) (B : Mat ι) : quad x Bᵀ = quad x B := by
  unfold quad; rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem cross_flip (x y : Vec ι) (B : Mat ι) : x ⬝ᵥ Bᵀ *ᵥ y = y ⬝ᵥ B *ᵥ x := by
  rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]

theorem form_flip (x y : Vec ι) (B : Mat ι) : form x y Bᵀ = star (form x y B) := by
  apply Complex.ext
  · simp [form, quad_flip]
  · simp [form, cross_flip]

theorem Frame.quad (h : Frame A) (x : Vec ι) : Pos fun i j => Clock.quad x (A i j) := by
  intro n c
  have := h.pos n fun i => c i • x
  simpa only [Clock.quad, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, ← mul_assoc, mul_comm (c _) (c _)] using this

/-- The table of complex values of a block. -/
def grid (A : ℕ → ℕ → Mat ι) (x y : Vec ι) (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := of fun i j => form x y (A i j)

theorem Frame.grid_pos (h : Frame A) (x y : Vec ι) (n : ℕ) : (grid A x y n).PosSemidef := by
  have herm : (grid A x y n).IsHermitian := by
    ext i j
    simp only [grid, conjTranspose_apply, of_apply]
    rw [h.flip i j, form_flip, star_star]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨herm, fun c => ?_⟩
  refine Complex.nonneg_iff.mpr ⟨?_, (herm.im_star_dotProduct_mulVec_self c).symm⟩
  set d : ℕ → ℂ := fun i => if hi : i < n then c ⟨i, hi⟩ else 0 with hd
  have dc (i : Fin n) : d i = c i := by simp [hd]
  have h1 := h.pos n fun i => (d i).re • x - (d i).im • y
  have h2 := h.pos n fun i => (d i).re • y + (d i).im • x
  refine (add_nonneg h1 h2).trans (le_of_eq ?_)
  simp only [dotProduct, mulVec, grid, of_apply, Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, ← Finset.sum_add_distrib, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← dc]
  have e (u v : Vec ι) : ∑ a, u a * ∑ b, A i j a b * v b = u ⬝ᵥ A i j *ᵥ v := rfl
  simp_rw [← Finset.mul_sum, e]
  simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add, sub_dotProduct, add_dotProduct,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, form, Clock.quad]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem Frame.power_pos (h : Frame A) (x y : Vec ι) (p n : ℕ) :
    (of fun i j : Fin n => form x y (A i j) ^ p).PosSemidef := by
  induction p with
  | zero =>
    have e : (of fun i j : Fin n => form x y (A i j) ^ 0) = vecMulVec (1 : Fin n → ℂ) (star 1) := by
      ext i j; simp [vecMulVec_apply]
    rw [e]; exact posSemidef_vecMulVec_self_star _
  | succ p ih =>
    have e : (of fun i j : Fin n => form x y (A i j) ^ (p + 1)) =
        (of fun i j : Fin n => form x y (A i j) ^ p) ⊙ grid A x y n := by
      ext i j; simp [grid, hadamard_apply, pow_succ]
    rw [e]; exact ih.hadamard (h.grid_pos x y n)

/-- **The real parts of the powers are positive kernels.** -/
theorem Frame.form (h : Frame A) (x y : Vec ι) (p : ℕ) : Pos fun i j => (Clock.form x y (A i j) ^ p).re := by
  intro n c
  have h1 := (Complex.nonneg_iff.mp ((h.power_pos x y p n).dotProduct_mulVec_nonneg fun i => (c i : ℂ))).1
  refine h1.trans (le_of_eq ?_)
  simp only [dotProduct, mulVec, of_apply, Pi.star_apply]
  simp_rw [Finset.mul_sum]
  rw [Complex.re_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum, Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : star (c i : ℂ) * (Clock.form x y (A i j) ^ p * (c j : ℂ)) = ((c i * c j : ℝ) : ℂ) * Clock.form x y (A i j) ^ p := by
    rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
  rw [e, Complex.re_ofReal_mul]

/-- A vector with rational entries. -/
def rat (q : ι → ℚ) : Vec ι := fun i => q i

omit [Fintype ι] in
theorem rat_dense : DenseRange (rat (ι := ι)) := DenseRange.piMap fun _ => Rat.denseRange_cast

theorem form_cont : Continuous fun z : (Vec ι × Vec ι) × Mat ι => form z.1.1 z.1.2 z.2 := by
  have c {f g : (Vec ι × Vec ι) × Mat ι → Vec ι} (hf : Continuous f) (hg : Continuous g) :
      Continuous fun z => f z ⬝ᵥ z.2 *ᵥ g z := hf.dotProduct (continuous_snd.matrix_mulVec hg)
  have a := continuous_fst.comp (continuous_fst (X := Vec ι × Vec ι) (Y := Mat ι))
  have b := continuous_snd.comp (continuous_fst (X := Vec ι × Vec ι) (Y := Mat ι))
  refine Continuous.congr
    ((Complex.continuous_ofReal.comp ((c a a).add (c b b))).add
      ((Complex.continuous_ofReal.comp ((c a b).sub (c b a))).mul (continuous_const (y := Complex.I)))) fun z => ?_
  exact Complex.re_add_im (form z.1.1 z.1.2 z.2)

/-- Rational vectors decide positivity of all powers. -/
theorem powers_rat {B : Mat ι} (h : ∀ (x y : ι → ℚ) (p : ℕ), 0 ≤ (form (rat x) (rat y) B ^ p).re) : Powers B := by
  intro x y p
  have cl : IsClosed {z : Vec ι × Vec ι | 0 ≤ (form z.1 z.2 B ^ p).re} :=
    isClosed_le continuous_const (Complex.continuous_re.comp ((form_cont.comp (continuous_id.prodMk continuous_const)).pow p))
  have d := (rat_dense (ι := ι)).prodMap (rat_dense (ι := ι))
  have := cl.closure_subset_iff.mpr (range_subset_iff.mpr fun q : (ι → ℚ) × (ι → ℚ) => h q.1 q.2 p) (d (x, y))
  exact this

theorem powers_closed : IsClosed {B : Mat ι | Powers B} := by
  simp only [Powers, ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun p => ?_
  have d : Continuous fun B : Mat ι => (((x, y) : Vec ι × Vec ι), B) := continuous_const.prodMk continuous_id
  have c : Continuous fun B : Mat ι => form x y B := form_cont.comp d
  exact isClosed_le continuous_const (Complex.continuous_re.comp (c.pow p))

/-- Rational vectors separate positive semidefinite matrices. -/
theorem quad_sep {B C : Mat ι} (hB : 0 ≤ B) (hC : 0 ≤ C) (h : ∀ q : ι → ℚ, quad (rat q) B = quad (rat q) C) : B = C := by
  have e (x : Vec ι) : quad x B = quad x C := by
    have k (D : Mat ι) : Continuous fun x : Vec ι => quad x D :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    exact congrFun (rat_dense.equalizer (k B) (k C) (funext h)) x
  exact le_antisymm (quad_le hB hC fun x => (e x).le) (quad_le hC hB fun x => (e x).ge)
end Projection.Clock.Bulk
#print axioms Projection.Clock.Bulk.Frame.form
#print axioms Projection.Clock.Bulk.powers_rat
#print axioms Projection.Clock.Bulk.quad_sep
