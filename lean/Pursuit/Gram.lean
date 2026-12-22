import Pursuit.Bulk
/-! **Overlap kernels as inner products of finite vectors.** -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate
noncomputable section
namespace Projection.Gibbs
variable {S : Type} [MeasurableSpace S]

/-- A real kernel given by finite vectors. -/
def Gram (q : S → S → ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : S → κ → ℝ), Measurable v ∧ ∀ x y, q x y = ∑ i, v x i * v y i

/-- A complex kernel given by finite vectors. -/
def CGram (q : S → S → ℂ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : S → κ → ℂ), Measurable v ∧ ∀ x y, q x y = ∑ i, conj (v x i) * v y i

theorem Gram.one : Gram fun _ _ : S => 1 := ⟨Unit, inferInstance, fun _ _ => 1, measurable_const, fun _ _ => by simp⟩
theorem CGram.one : CGram fun _ _ : S => 1 := ⟨Unit, inferInstance, fun _ _ => 1, measurable_const, fun _ _ => by simp⟩

theorem Gram.mul {p q : S → S → ℝ} (hp : Gram p) (hq : Gram q) : Gram fun x y => p x y * q x y := by
  obtain ⟨κ, _, v, mv, ev⟩ := hp
  obtain ⟨κ', _, w, mw, ew⟩ := hq
  refine ⟨κ × κ', inferInstance, fun x i => v x i.1 * w x i.2, by fun_prop, fun x y => ?_⟩
  simp only
  rw [ev, ew, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem CGram.mul {p q : S → S → ℂ} (hp : CGram p) (hq : CGram q) : CGram fun x y => p x y * q x y := by
  obtain ⟨κ, _, v, mv, ev⟩ := hp
  obtain ⟨κ', _, w, mw, ew⟩ := hq
  refine ⟨κ × κ', inferInstance, fun x i => v x i.1 * w x i.2, by fun_prop, fun x y => ?_⟩
  simp only
  rw [ev, ew, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem CGram.pow {q : S → S → ℂ} (hq : CGram q) (n : ℕ) : CGram fun x y => q x y ^ n := by
  induction n with
  | zero => simpa using CGram.one
  | succ n ih => simpa only [pow_succ] using ih.mul hq

theorem CGram.re {q : S → S → ℂ} (hq : CGram q) : Gram fun x y => (q x y).re := by
  obtain ⟨κ, _, v, mv, ev⟩ := hq
  refine ⟨κ ⊕ κ, inferInstance, fun x => Sum.elim (fun i => (v x i).re) fun i => (v x i).im, ?_, fun x y => ?_⟩
  · refine measurable_pi_lambda _ fun i => ?_
    rcases i with i | i
    · exact Complex.measurable_re.comp ((measurable_pi_apply i).comp mv)
    · exact Complex.measurable_im.comp ((measurable_pi_apply i).comp mv)
  · simp only
    rw [ev, Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp

open Projection.Clock Projection.Clock.Bulk Projection.Ordered
variable {ι : Type} [Fintype ι] {N : ℕ}

/-- The overlap of two frames. -/
def overlap (U V : Matrix (Fin N) ι ℝ) : Mat ι := Uᵀ * V

theorem quad_overlap (x y : Vec ι) (U V : Matrix (Fin N) ι ℝ) : x ⬝ᵥ overlap U V *ᵥ y = ∑ a, (U *ᵥ x) a * (V *ᵥ y) a := by
  rw [overlap, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl

variable {F : S → Matrix (Fin N) ι ℝ}

theorem form_gram (hF : ∀ a i, Measurable fun x => F x a i) (x y : Vec ι) : CGram fun u v => form x y (overlap (F u) (F v)) := by
  have m (z : Vec ι) (a) : Measurable fun u => (F u *ᵥ z) a := by
    simp only [mulVec, dotProduct]
    exact Finset.measurable_fun_sum _ fun i _ => (hF a i).mul_const _
  refine ⟨Fin N, inferInstance, fun u a => ⟨(F u *ᵥ x) a, (F u *ᵥ y) a⟩, ?_, fun u v => ?_⟩
  · refine measurable_pi_lambda _ fun a => ?_
    have : (fun u => (⟨(F u *ᵥ x) a, (F u *ᵥ y) a⟩ : ℂ)) = fun u => ((F u *ᵥ x) a : ℂ) + ((F u *ᵥ y) a : ℂ) * Complex.I := by
      funext u; apply Complex.ext <;> simp
    simp only [this]
    exact (Complex.measurable_ofReal.comp (m x a)).add ((Complex.measurable_ofReal.comp (m y a)).mul_const _)
  · apply Complex.ext
    · simp only [form, quad, quad_overlap, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp
    · simp only [form, quad_overlap, Complex.im_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp; ring

/-- The number of tree factors in a product of kernels. -/
def trees (l : List (Name ι)) : ℕ := (l.filter fun k => k.isNone).length

/-- The matrix factors of a product of kernels. -/
def spins (l : List (Name ι)) (R : Mat ι) : ℝ := mono l (R, 1)

theorem mono_split (l : List (Name ι)) (z : Block ι) : mono l z = z.2 ^ trees l * spins l z.1 := by
  induction l with
  | nil => simp [mono, trees, spins]
  | cons k l ih =>
    have e (z : Block ι) : mono (k :: l) z = base k z * mono l z := by simp [mono, cbase]
    rw [spins, e, e, ih, spins]
    cases k with
    | none => simp [trees, base, pow_succ]; ring
    | some q => simp [trees, base]; ring

theorem spins_gram (hF : ∀ a i, Measurable fun x => F x a i) (l : List (Name ι)) : Gram fun u v => spins l (overlap (F u) (F v)) := by
  induction l with
  | nil => simpa [spins, mono] using Gram.one
  | cons k l ih =>
    have e (R : Mat ι) : spins (k :: l) R = base k (R, 1) * spins l R := by simp [spins, mono, cbase]
    simp_rw [e]
    cases k with
    | none => simpa [base] using ih
    | some q => exact Gram.mul ((form_gram hF _ _).pow q.2.2).re ih
end Projection.Gibbs
#print axioms Projection.Gibbs.spins_gram
#print axioms Projection.Gibbs.mono_split
