import Pursuit.Gram
/-! **The vectors of a kernel depend smoothly on the frame.** Each product of kernels is an inner
product of vectors that are polynomials in the entries of the frame. The kernel itself is a smooth
function of the overlap, with a bounded derivative on contractions. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology ComplexConjugate
noncomputable section
namespace Projection.Gibbs
open Projection.Clock Projection.Clock.Bulk Projection.Ordered
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A real kernel given by finite vectors that depend smoothly on the point. -/
def SGram (q : E → E → ℝ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : E → κ → ℝ), ContDiff ℝ 1 v ∧ ∀ x y, q x y = ∑ i, v x i * v y i

/-- The same for a complex kernel. -/
def SCGram (q : E → E → ℂ) : Prop := ∃ (κ : Type) (_ : Fintype κ) (v : E → κ → ℂ), ContDiff ℝ 1 v ∧ ∀ x y, q x y = ∑ i, conj (v x i) * v y i

theorem SGram.one : SGram fun _ _ : E => 1 := ⟨Unit, inferInstance, fun _ _ => 1, contDiff_const, fun _ _ => by simp⟩
theorem SCGram.one : SCGram fun _ _ : E => 1 := ⟨Unit, inferInstance, fun _ _ => 1, contDiff_const, fun _ _ => by simp⟩

theorem SGram.mul {p q : E → E → ℝ} (hp : SGram p) (hq : SGram q) : SGram fun x y => p x y * q x y := by
  obtain ⟨κ, _, v, mv, ev⟩ := hp
  obtain ⟨κ', _, w, mw, ew⟩ := hq
  refine ⟨κ × κ', inferInstance, fun x i => v x i.1 * w x i.2, contDiff_pi.mpr fun i => (contDiff_pi.mp mv i.1).mul (contDiff_pi.mp mw i.2), fun x y => ?_⟩
  simp only
  rw [ev, ew, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem SCGram.mul {p q : E → E → ℂ} (hp : SCGram p) (hq : SCGram q) : SCGram fun x y => p x y * q x y := by
  obtain ⟨κ, _, v, mv, ev⟩ := hp
  obtain ⟨κ', _, w, mw, ew⟩ := hq
  refine ⟨κ × κ', inferInstance, fun x i => v x i.1 * w x i.2, contDiff_pi.mpr fun i => (contDiff_pi.mp mv i.1).mul (contDiff_pi.mp mw i.2), fun x y => ?_⟩
  simp only
  rw [ev, ew, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem SCGram.pow {q : E → E → ℂ} (hq : SCGram q) (n : ℕ) : SCGram fun x y => q x y ^ n := by
  induction n with
  | zero => simpa using SCGram.one
  | succ n ih => simpa only [pow_succ] using ih.mul hq

theorem SCGram.re {q : E → E → ℂ} (hq : SCGram q) : SGram fun x y => (q x y).re := by
  obtain ⟨κ, _, v, mv, ev⟩ := hq
  refine ⟨κ ⊕ κ, inferInstance, fun x => Sum.elim (fun i => (v x i).re) fun i => (v x i).im, contDiff_pi.mpr fun i => ?_, fun x y => ?_⟩
  · rcases i with i | i
    · exact Complex.reCLM.contDiff.comp (contDiff_pi.mp mv i)
    · exact Complex.imCLM.contDiff.comp (contDiff_pi.mp mv i)
  · simp only
    rw [ev, Complex.re_sum, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp

variable {ι : Type} [Fintype ι] {N : ℕ}

theorem entry_smooth {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (a : m) (i : n) : ContDiff ℝ 1 fun U : Matrix m n ℝ => U a i :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ a i)).contDiff

variable [DecidableEq ι]

theorem form_sgram (x y : Vec ι) : SCGram fun U V : Matrix (Fin N) ι ℝ => form x y (overlap U V) := by
  have m (z : Vec ι) (a) : ContDiff ℝ 1 fun U : Matrix (Fin N) ι ℝ => (U *ᵥ z) a := by
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun i _ => (entry_smooth a i).mul contDiff_const
  refine ⟨Fin N, inferInstance, fun u a => ⟨(u *ᵥ x) a, (u *ᵥ y) a⟩, contDiff_pi.mpr fun a => ?_, fun u v => ?_⟩
  · have : (fun u : Matrix (Fin N) ι ℝ => (⟨(u *ᵥ x) a, (u *ᵥ y) a⟩ : ℂ)) = fun u => ((u *ᵥ x) a : ℂ) + ((u *ᵥ y) a : ℂ) * Complex.I := by
      funext u; apply Complex.ext <;> simp
    rw [this]
    exact (Complex.ofRealCLM.contDiff.comp (m x a)).add ((Complex.ofRealCLM.contDiff.comp (m y a)).mul contDiff_const)
  · apply Complex.ext
    · simp only [form, quad, quad_overlap, Complex.re_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp
    · simp only [form, quad_overlap, Complex.im_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by simp; ring

omit [DecidableEq ι] in
theorem spins_cons (k : Name ι) (l : List (Name ι)) (R : Mat ι) : spins (k :: l) R = base k (R, 1) * spins l R := by simp [spins, mono, cbase]

variable (N) in
/-- **Smooth vectors for a product of kernels.** -/
theorem spins_sgram (l : List (Name ι)) : SGram fun U V : Matrix (Fin N) ι ℝ => spins l (overlap U V) := by
  induction l with
  | nil => simpa [spins, mono] using SGram.one
  | cons k l ih =>
    simp_rw [spins_cons]
    cases k with
    | none => simpa [base] using ih
    | some q => exact SGram.mul ((form_sgram _ _).pow q.2.2).re ih

theorem form_smooth (x y : Vec ι) : ContDiff ℝ 1 fun R : Mat ι => form x y R := by
  have q (a b : Vec ι) : ContDiff ℝ 1 fun R : Mat ι => a ⬝ᵥ R *ᵥ b := by
    simp only [mulVec, dotProduct]
    exact ContDiff.sum fun i _ => contDiff_const.mul (ContDiff.sum fun j _ => (entry_smooth i j).mul contDiff_const)
  have : (fun R : Mat ι => form x y R) = fun R => ((form x y R).re : ℂ) + ((form x y R).im : ℂ) * Complex.I := by
    funext R; exact (Complex.re_add_im _).symm
  rw [this]
  have h1 : ContDiff ℝ 1 fun R : Mat ι => (form x y R).re := (q x x).add (q y y)
  have h2 : ContDiff ℝ 1 fun R : Mat ι => (form x y R).im := (q x y).sub (q y x)
  exact (Complex.ofRealCLM.contDiff.comp h1).add ((Complex.ofRealCLM.contDiff.comp h2).mul contDiff_const)

/-- A product of kernels is a smooth function of the overlap. -/
theorem spins_smooth (l : List (Name ι)) : ContDiff ℝ 1 (spins l) := by
  induction l with
  | nil =>
    have : (spins [] : Mat ι → ℝ) = fun _ => 1 := by funext R; simp [spins, mono]
    rw [this]; exact contDiff_const
  | cons k l ih =>
    have : spins (k :: l) = fun R : Mat ι => base k (R, 1) * spins l R := funext fun R => spins_cons k l R
    rw [this]
    refine ContDiff.mul ?_ ih
    cases k with
    | none => exact contDiff_const
    | some q => exact Complex.reCLM.contDiff.comp ((form_smooth _ _).pow q.2.2)

theorem steep_exists (l : List (Name ι)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ R : Mat ι, ‖R‖ ≤ 1 → ‖fderiv ℝ (spins l) R‖ ≤ K := by
  have : ProperSpace (Mat ι) := FiniteDimensional.proper ℝ _
  have c := ((spins_smooth l).continuous_fderiv one_ne_zero).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Mat ι) 1).exists_bound_of_continuousOn c.continuousOn
  refine ⟨|K|, abs_nonneg _, fun R hR => ?_⟩
  have h := hK R (by simpa using hR)
  rw [norm_norm] at h
  exact h.trans (le_abs_self _)

/-- A bound for the derivative on contractions. -/
def steep (l : List (Name ι)) : ℝ := (steep_exists l).choose

theorem steep_nonneg (l : List (Name ι)) : 0 ≤ steep l := (steep_exists l).choose_spec.1

theorem steep_le (l : List (Name ι)) {R : Mat ι} (hR : ‖R‖ ≤ 1) : ‖fderiv ℝ (spins l) R‖ ≤ steep l := (steep_exists l).choose_spec.2 R hR

/-- The change of a product of kernels between two contractions. -/
theorem spins_lip (l : List (Name ι)) {R R' : Mat ι} (hR : ‖R‖ ≤ 1) (hR' : ‖R'‖ ≤ 1) : |spins l R - spins l R'| ≤ steep l * ‖R - R'‖ := by
  have h := (convex_closedBall (0 : Mat ι) 1).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := spins l) (C := steep l) (x := R') (y := R)
    (fun x _ => ((spins_smooth l).differentiable one_ne_zero) x) (fun x hx => steep_le l (by simpa using hx)) (by simpa using hR') (by simpa using hR)
  simpa using h
end Projection.Gibbs
#print axioms Projection.Gibbs.spins_sgram
#print axioms Projection.Gibbs.spins_smooth
#print axioms Projection.Gibbs.spins_lip
