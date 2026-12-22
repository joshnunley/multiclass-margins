import Pursuit.QuadTree
/-! **The recursion along the tree for an energy that is almost a quadratic function.** The energy may
be lower than the quadratic function by a small multiple of a sum of exponentials. One step of the
recursion keeps this form, so the value at the root is lower by such a sum too. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

section step
variable {X : Type} [MeasurableSpace X] {κ : Measure X} [IsProbabilityMeasure κ]

/-- **One step for a function that is lower by a small amount.** -/
theorem up_low {s : ℝ} {f g φ : X → ℝ} (hf : FiniteStep s κ f) (hg : FiniteStep s κ g) (low : ∀ x, f x - φ x ≤ g x) (hφ : Integrable (fun x => φ x * Real.exp (s * f x)) κ) {m : ℝ}
    (hm : ∫ x, φ x * Real.exp (s * f x) ∂κ ≤ m * ∫ x, Real.exp (s * f x) ∂κ) : up s κ f - m ≤ up s κ g := by
  have p := hf.Z_pos
  have p' := hg.Z_pos
  have s0 := hf.pos
  have i1 : Integrable (fun x => Real.exp (-(s * m)) * ((1 + s * m) * Real.exp (s * f x) - s * (φ x * Real.exp (s * f x)))) κ := ((hf.fin.const_mul _).sub (hφ.const_mul _)).const_mul _
  have e : Real.exp (-(s * m)) * Z s κ f ≤ Z s κ g := by
    have l : ∫ x, Real.exp (-(s * m)) * ((1 + s * m) * Real.exp (s * f x) - s * (φ x * Real.exp (s * f x))) ∂κ ≤ ∫ x, Real.exp (s * g x) ∂κ := by
      refine integral_mono i1 hg.fin fun x => ?_
      have a := Real.add_one_le_exp (s * m - s * φ x)
      have b : Real.exp (s * f x - s * φ x) ≤ Real.exp (s * g x) := Real.exp_le_exp.mpr (by nlinarith [low x])
      have c : Real.exp (s * f x - s * φ x) = Real.exp (-(s * m)) * (Real.exp (s * m - s * φ x) * Real.exp (s * f x)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      simp only
      refine le_trans ?_ b
      rw [c]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      nlinarith [Real.exp_pos (s * f x), mul_le_mul_of_nonneg_right a (Real.exp_pos (s * f x)).le]
    rw [integral_const_mul, integral_sub (hf.fin.const_mul _) (hφ.const_mul _), integral_const_mul, integral_const_mul] at l
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) l
    change ∫ x, Real.exp (s * f x) ∂κ ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hm s0.le]
  have l := Real.log_le_log (mul_pos (Real.exp_pos _) p) e
  rw [Real.log_mul (Real.exp_pos _).ne' p.ne', Real.log_exp] at l
  unfold up
  rw [sub_le_iff_le_add, div_le_iff₀ s0, add_mul, div_mul_cancel₀ _ s0.ne']
  linarith
end step

variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- The sum of the exponentials of the coordinates. -/
def bump (t : ℝ) (E : Mat r) (w : n → r → ℝ) : ℝ := ∑ a, ∑ β, (Real.exp (t * (E *ᵥ w a) β) + Real.exp (-t * (E *ᵥ w a) β))

theorem bump_nonneg (t : ℝ) (E : Mat r) (w : n → r → ℝ) : 0 ≤ bump t E w :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (add_pos (Real.exp_pos _) (Real.exp_pos _)).le

/-- A unit vector in one row. -/
def poke (a : n) (β : r) (c : ℝ) : n → r → ℝ := fun a' => if a' = a then c • Pi.single β 1 else 0

theorem frm_poke {E : Mat r} (hE : Eᵀ = E) (w : n → r → ℝ) (a : n) (β : r) (c : ℝ) : frm E (fun a' => w a' + poke a β c a') = frm E w + 2 * c * (E *ᵥ w a) β + c ^ 2 * E β β := by
  have one (a' : n) : (w a' + poke a β c a') ⬝ᵥ (E *ᵥ (w a' + poke a β c a')) = w a' ⬝ᵥ (E *ᵥ w a') + if a' = a then 2 * c * (E *ᵥ w a) β + c ^ 2 * E β β else 0 := by
    by_cases h : a' = a
    · subst h
      have sy : w a' ⬝ᵥ (E *ᵥ Pi.single β 1) = (E *ᵥ w a') β := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hE, dotProduct_single, mul_one]
      have q : (Pi.single β (1:ℝ) : r → ℝ) ⬝ᵥ (E *ᵥ Pi.single β 1) = E β β := by
        rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
      simp only [poke, if_true, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, sy, q, single_dotProduct, one_mul]
      ring
    · simp [poke, h]
  simp only [frm, one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

/-- **The mean of an exponential for the reweighted step.** -/
theorem quad_poke {D₀ A : Mat r} {s : ℝ} (hs : 0 < s) (h0 : D₀.PosDef) (C : ℝ) (w : n → r → ℝ) (t : ℝ) (a : n) (β : r) :
    Integrable (fun x : n × r → ℝ => Real.exp (t * ((D₀ + s • (A * Aᵀ))⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2))) (gauss (n × r)) ∧
    ∫ x : n × r → ℝ, Real.exp (t * ((D₀ + s • (A * Aᵀ))⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) =
      Real.exp (t * (D₀⁻¹ *ᵥ w a) β) * Real.exp (t ^ 2 / 2 * ((D₀⁻¹ β β - (D₀ + s • (A * Aᵀ))⁻¹ β β) / s)) *
        ∫ x : n × r → ℝ, Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) := by
  obtain ⟨D1, -, -, -⟩ := step_mats (A := A) hs h0
  obtain ⟨I, u⟩ := quad_step (n := n) (A := A) hs h0 C w
  obtain ⟨I', u'⟩ := quad_step (n := n) (A := A) hs h0 C fun a' => w a' + poke a β (t / s) a'
  set D : Mat r := D₀ + s • (A * Aᵀ) with hD
  have Ds : (D⁻¹)ᵀ = D⁻¹ := by
    have := D1.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have Es : (D₀⁻¹)ᵀ = D₀⁻¹ := by
    have := h0.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have s1 := hs.ne'
  have ex (x : n × r → ℝ) : Real.exp (t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) =
      Real.exp (-(t ^ 2 / (2 * s) * D⁻¹ β β)) * Real.exp (s * (C + frm D⁻¹ (fun a' => w a' + poke a β (t / s) a' + A *ᵥ line x a') / 2)) := by
    have e : (fun a' => w a' + poke a β (t / s) a' + A *ᵥ line x a') = fun a' => (w a' + A *ᵥ line x a') + poke a β (t / s) a' := funext fun a' => add_right_comm _ _ _
    rw [e, frm_poke Ds (fun a' => w a' + A *ᵥ line x a'), ← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  simp only [ex]
  refine ⟨I'.const_mul _, ?_⟩
  rw [integral_const_mul]
  have p : 0 < ∫ x : n × r → ℝ, Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) := integral_exp_pos I
  have p' : 0 < ∫ x : n × r → ℝ, Real.exp (s * (C + frm D⁻¹ (fun a' => w a' + poke a β (t / s) a' + A *ᵥ line x a') / 2)) ∂gauss (n × r) := integral_exp_pos I'
  change Real.log (∫ x : n × r → ℝ, Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r)) / s = _ at u
  change Real.log (∫ x : n × r → ℝ, Real.exp (s * (C + frm D⁻¹ (fun a' => w a' + poke a β (t / s) a' + A *ᵥ line x a') / 2)) ∂gauss (n × r)) / s = _ at u'
  rw [div_eq_iff s1] at u u'
  rw [← Real.exp_log p, ← Real.exp_log p', u, u', frm_poke Es, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  field_simp
  ring

/-- **One step for the sum of the exponentials.** -/
theorem quad_bump {D₀ A : Mat r} {s : ℝ} (hs : 0 < s) (h0 : D₀.PosDef) (C : ℝ) (w : n → r → ℝ) (t : ℝ) {e : ℝ} (he : ∀ β, D₀⁻¹ β β - (D₀ + s • (A * Aᵀ))⁻¹ β β ≤ s * e) :
    Integrable (fun x : n × r → ℝ => bump t (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) * Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2))) (gauss (n × r)) ∧
    ∫ x : n × r → ℝ, bump t (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) * Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) ≤
      Real.exp (t ^ 2 / 2 * e) * bump t D₀⁻¹ w * ∫ x : n × r → ℝ, Real.exp (s * (C + frm (D₀ + s • (A * Aᵀ))⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) ∂gauss (n × r) := by
  set D : Mat r := D₀ + s • (A * Aᵀ) with hD
  set G : (n × r → ℝ) → ℝ := fun x => Real.exp (s * (C + frm D⁻¹ (fun a => w a + A *ᵥ line x a) / 2)) with hG
  have o (t' : ℝ) (a : n) (β : r) := quad_poke (n := n) (A := A) hs h0 C w t' a β
  have ex (x : n × r → ℝ) : bump t D⁻¹ (fun a => w a + A *ᵥ line x a) * G x =
      ∑ a, ∑ β, (Real.exp (t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x + Real.exp (-t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x) := by
    simp only [bump, Finset.sum_mul, add_mul]
  have i0 (a : n) (β : r) : Integrable (fun x : n × r → ℝ => Real.exp (t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x + Real.exp (-t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x) (gauss (n × r)) := (o t a β).1.add (o (-t) a β).1
  have i1 (a : n) : Integrable (fun x : n × r → ℝ => ∑ β, (Real.exp (t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x + Real.exp (-t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x)) (gauss (n × r)) := integrable_finsetSum _ fun β _ => i0 a β
  have G0 : 0 ≤ ∫ x, G x ∂gauss (n × r) := integral_nonneg fun x => (Real.exp_pos _).le
  have le (t' : ℝ) (ht : t' ^ 2 = t ^ 2) (a : n) (β : r) : ∫ x : n × r → ℝ, Real.exp (t' * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x ∂gauss (n × r) ≤ Real.exp (t ^ 2 / 2 * e) * Real.exp (t' * (D₀⁻¹ *ᵥ w a) β) * ∫ x, G x ∂gauss (n × r) := by
    refine (le_of_eq (o t' a β).2).trans (mul_le_mul_of_nonneg_right ?_ G0)
    rw [mul_comm, ht]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))) (Real.exp_pos _).le
    rw [div_le_iff₀ hs, mul_comm]; exact he β
  have ex' : (fun x : n × r → ℝ => bump t D⁻¹ (fun a => w a + A *ᵥ line x a) * G x) = fun x => ∑ a, ∑ β, (Real.exp (t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x + Real.exp (-t * (D⁻¹ *ᵥ (w a + A *ᵥ line x a)) β) * G x) := funext ex
  change Integrable (fun x : n × r → ℝ => bump t D⁻¹ (fun a => w a + A *ᵥ line x a) * G x) _ ∧ ∫ x : n × r → ℝ, bump t D⁻¹ (fun a => w a + A *ᵥ line x a) * G x ∂_ ≤ _
  rw [ex']
  refine ⟨integrable_finsetSum _ fun a _ => i1 a, ?_⟩
  rw [integral_finsetSum _ fun a _ => i1 a, bump, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ fun β _ => i0 a β, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [integral_add (o t a β).1 (o (-t) a β).1, mul_add, add_mul]
  exact add_le_add (le t rfl a β) (le (-t) (neg_sq t) a β)

/-- **The value at the root is above a quadratic function**, up to the exponentials. -/
theorem value_quad_ge {b : (n × r → ℝ) → ℝ} (hb : Light (gauss (n × r)) b) (t : ℝ) : ∀ (k : ℕ) (s : Fin k → ℝ) (_ : ∀ i, 0 < s i) (D : Fin (k + 1) → Mat r) (A : Fin k → Mat r) (_ : (D 0).PosDef)
    (_ : ∀ i, D i.succ = D i.castSucc + s i • (A i * (A i)ᵀ)) (e : Fin k → ℝ) (_ : ∀ i β, (D i.castSucc)⁻¹ β β - (D i.succ)⁻¹ β β ≤ s i * e i)
    {P : Type} [MeasurableSpace P] {a : P → ℝ} {f : P × (Fin k → (n × r → ℝ)) → ℝ} (_ : Tame b a f) (w : P → n → r → ℝ) (C c : ℝ) (_ : 0 ≤ c)
    (_ : ∀ p x, C + frm (D (Fin.last k))⁻¹ (fun i => w p i + ∑ j, A j *ᵥ line (x j) i) / 2 - c * bump t (D (Fin.last k))⁻¹ (fun i => w p i + ∑ j, A j *ᵥ line (x j) i) ≤ f (p, x)) (p : P),
    C + Fintype.card n / 2 * ∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i + frm (D 0)⁻¹ (w p) / 2 - c * Real.exp (t ^ 2 / 2 * ∑ i, e i) * bump t (D 0)⁻¹ (w p) ≤
      value (gauss (n × r)) k s f p := by
  intro k
  induction k with
  | zero =>
    intro s hs D A h0 st e he P _ a f hf w C c c0 le p
    have := le p Fin.elim0
    simpa [value] using this
  | succ k ih =>
    intro s hs D A h0 st e he P _ a f hf w C c c0 le p
    have h1 : (D 1).PosDef := steps_pos hs h0 st 1
    have e1 : D 1 = D 0 + s 0 • (A 0 * (A 0)ᵀ) := st 0
    set d : ℝ := Fintype.card n / 2 * ∑ i : Fin k, (Real.log (D i.succ.succ).det - Real.log (D i.castSucc.succ).det) / s i.succ with hd
    set c' : ℝ := c * Real.exp (t ^ 2 / 2 * ∑ i : Fin k, e i.succ) with hc'
    have c0' : 0 ≤ c' := mul_nonneg c0 (Real.exp_pos _).le
    have q := ih (Fin.tail s) (fun i => hs _) (fun i => D i.succ) (Fin.tail A) h1 (fun i => st i.succ) (fun i => e i.succ) (fun i β => he i.succ β) (P := P × (n × r → ℝ)) hf.shift
      (fun q i => w q.1 i + A 0 *ᵥ line q.2 i) C c c0 fun q x => by
        refine (le_of_eq ?_).trans (le q.1 (Fin.cons q.2 x))
        have : (fun i => w q.1 i + A 0 *ᵥ line q.2 i + ∑ j, Fin.tail A j *ᵥ line (x j) i) = fun i => w q.1 i + ∑ j, A j *ᵥ line ((Fin.cons q.2 x : Fin (k + 1) → n × r → ℝ) j) i := by
          funext i
          rw [Fin.sum_univ_succ, Fin.cons_zero, add_assoc]
          rfl
        rw [Fin.succ_last, this]
    have q' (x : n × r → ℝ) : (C + d) + frm (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i) / 2 - c' * bump t (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i) ≤
        value (gauss (n × r)) k (Fin.tail s) (shift f) (p, x) := by
      have := q (p, x)
      rw [← e1]; exact this
    obtain ⟨I, u⟩ := quad_step (n := n) (A := A 0) (hs 0) h0 (C + d) (w p)
    obtain ⟨J, l⟩ := quad_bump (n := n) (A := A 0) (hs 0) h0 (C + d) (w p) t (e := e 0) fun β => by rw [← e1]; exact he 0 β
    have cont : Continuous fun x : n × r → ℝ => (C + d) + frm (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i) / 2 := by
      have cl (a : n) : Continuous fun x : n × r → ℝ => w p a + A 0 *ᵥ line x a :=
        continuous_const.add (Continuous.matrix_mulVec continuous_const (continuous_pi fun γ => continuous_apply (a, γ)))
      exact continuous_const.add ((continuous_finsetSum _ fun a _ => (cl a).dotProduct (Continuous.matrix_mulVec continuous_const (cl a))).div_const 2)
    have st1 : FiniteStep (s 0) (gauss (n × r)) fun x => value (gauss (n × r)) k (Fin.tail s) (shift f) (p, x) := hf.shift.finite hb (fun i => hs _) (hs 0) p
    have Jc := J.const_mul c'
    simp only [← mul_assoc] at Jc
    have fin := up_low (s := s 0) (κ := gauss (n × r)) ⟨hs 0, cont.measurable, I⟩ st1 (φ := fun x => c' * bump t (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i)) q' Jc
      (m := c' * (Real.exp (t ^ 2 / 2 * e 0) * bump t (D 0)⁻¹ (w p))) (by
        simp only [mul_assoc c']
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left l c0')
    rw [u] at fin
    refine (le_of_eq ?_).trans fin
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := e), mul_add, mul_add, Real.exp_add, hc', hd, ← e1]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_castSucc]
    ring
end Projection.Gibbs
#print axioms Projection.Gibbs.up_low
#print axioms Projection.Gibbs.value_quad_ge
