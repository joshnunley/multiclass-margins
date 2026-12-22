import Pursuit.QuadStep
import Pursuit.RootSteady
import Pursuit.TightEvent
/-! **The recursion along the tree for an energy below a quadratic function.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]

/-- All matrices of the recursion are positive. -/
theorem steps_pos {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {D : Fin (k + 1) → Mat r} {A : Fin k → Mat r} (h0 : (D 0).PosDef)
    (st : ∀ i, D i.succ = D i.castSucc + s i • (A i * (A i)ᵀ)) (i : Fin (k + 1)) : (D i).PosDef := by
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => rw [st i]; exact (step_mats (hs i) ih).1

/-- **The value at the root is below a quadratic function.** -/
theorem value_quad_le {b : (n × r → ℝ) → ℝ} (hb : Light (gauss (n × r)) b) : ∀ (k : ℕ) (s : Fin k → ℝ) (_ : ∀ i, 0 < s i) (D : Fin (k + 1) → Mat r) (A : Fin k → Mat r) (_ : (D 0).PosDef)
    (_ : ∀ i, D i.succ = D i.castSucc + s i • (A i * (A i)ᵀ)) {P : Type} [MeasurableSpace P] {a : P → ℝ} {f : P × (Fin k → (n × r → ℝ)) → ℝ} (_ : Tame b a f) (w : P → n → r → ℝ) (C : ℝ)
    (_ : ∀ p x, f (p, x) ≤ C + frm (D (Fin.last k))⁻¹ (fun i => w p i + ∑ j, A j *ᵥ line (x j) i) / 2) (p : P),
    value (gauss (n × r)) k s f p ≤ C + Fintype.card n / 2 * ∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i + frm (D 0)⁻¹ (w p) / 2 := by
  intro k
  induction k with
  | zero =>
    intro s hs D A h0 st P _ a f hf w C le p
    have := le p Fin.elim0
    simpa [value] using this
  | succ k ih =>
    intro s hs D A h0 st P _ a f hf w C le p
    have h1 : (D 1).PosDef := steps_pos hs h0 st 1
    have e1 : D 1 = D 0 + s 0 • (A 0 * (A 0)ᵀ) := st 0
    set c : ℝ := Fintype.card n / 2 * ∑ i : Fin k, (Real.log (D i.succ.succ).det - Real.log (D i.castSucc.succ).det) / s i.succ with hc
    have q := ih (Fin.tail s) (fun i => hs _) (fun i => D i.succ) (Fin.tail A) h1 (fun i => st i.succ) (P := P × (n × r → ℝ)) hf.shift
      (fun q i => w q.1 i + A 0 *ᵥ line q.2 i) C fun q x => by
        refine (le q.1 (Fin.cons q.2 x)).trans (le_of_eq ?_)
        rw [Fin.succ_last]
        congr 3
        funext i
        rw [Fin.sum_univ_succ, Fin.cons_zero, add_assoc]
        rfl
    have q' (x : n × r → ℝ) : value (gauss (n × r)) k (Fin.tail s) (shift f) (p, x) ≤ (C + c) + frm (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i) / 2 := by
      have := q (p, x)
      rw [← e1]; exact this
    obtain ⟨I, u⟩ := quad_step (n := n) (A := A 0) (hs 0) h0 (C + c) (w p)
    obtain ⟨K, hK⟩ := value_ok hb k (Fin.tail s) fun i => hs _
    have m := (hK hf.shift).1
    have mx : Measurable fun x : n × r → ℝ => value (gauss (n × r)) k (Fin.tail s) (shift f) (p, x) := m.comp measurable_prodMk_left
    have cont : Continuous fun x : n × r → ℝ => (C + c) + frm (D 0 + s 0 • (A 0 * (A 0)ᵀ))⁻¹ (fun i => w p i + A 0 *ᵥ line x i) / 2 := by
      have cl (a : n) : Continuous fun x : n × r → ℝ => w p a + A 0 *ᵥ line x a :=
        continuous_const.add (Continuous.matrix_mulVec continuous_const (continuous_pi fun γ => continuous_apply (a, γ)))
      exact continuous_const.add ((continuous_finsetSum _ fun a _ => (cl a).dotProduct (Continuous.matrix_mulVec continuous_const (cl a))).div_const 2)
    have I' : Integrable (fun x : n × r → ℝ => Real.exp (s 0 * value (gauss (n × r)) k (Fin.tail s) (shift f) (p, x))) (gauss (n × r)) := by
      refine I.mono' (mx.const_mul _).exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (q' x) (hs 0).le)
    have l := up_le_add (s := s 0) (κ := gauss (n × r)) ⟨hs 0, mx, I'⟩ ⟨hs 0, cont.measurable, I⟩ (c := 0) fun x => by rw [add_zero]; exact q' x
    rw [u, add_zero] at l
    refine l.trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, mul_add, hc, ← e1]
    simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, Fin.succ_castSucc]
    ring

/-- The mean of a quadratic form of a Gaussian array. -/
theorem frm_mean (D A : Mat r) : Integrable (fun x : n × r → ℝ => frm D fun a => A *ᵥ line x a) (gauss (n × r)) ∧
    ∫ x, frm D (fun a => A *ᵥ line x a) ∂gauss (n × r) = Fintype.card n * (D * (A * Aᵀ)).trace := by
  set B : Mat r := Aᵀ * D * A with hB
  have e (x : n × r → ℝ) : frm D (fun a => A *ᵥ line x a) = ∑ a, ∑ α, ∑ β, B α β * (x (a, α) * x (a, β)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    set u := line x a with hu
    have h3 : (A *ᵥ u) ⬝ᵥ (D *ᵥ (A *ᵥ u)) = u ⬝ᵥ (B *ᵥ u) := by
      rw [hB, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    rw [h3]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    simp only [hu, line]; ring
  have i (p q : n × r) : Integrable (fun x : n × r → ℝ => x p * x q) (gauss (n × r)) := by
    have := ((prod_memLp p q).integrable one_le_two).add (integrable_const ((1 : Mat (n × r)) p q))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  have v (p q : n × r) : ∫ x : n × r → ℝ, x p * x q ∂gauss (n × r) = (1 : Mat (n × r)) p q := by
    have := prod_mean p q
    rw [integral_sub (i p q) (integrable_const _), integral_const, probReal_univ, one_smul] at this
    linarith
  have i1 (a : n) (α β : r) : Integrable (fun x : n × r → ℝ => B α β * (x (a, α) * x (a, β))) (gauss (n × r)) := (i _ _).const_mul _
  have i2 (a : n) (α : r) : Integrable (fun x : n × r → ℝ => ∑ β, B α β * (x (a, α) * x (a, β))) (gauss (n × r)) := integrable_finsetSum _ fun β _ => i1 a α β
  have i3 (a : n) : Integrable (fun x : n × r → ℝ => ∑ α, ∑ β, B α β * (x (a, α) * x (a, β))) (gauss (n × r)) := integrable_finsetSum _ fun α _ => i2 a α
  simp only [e]
  refine ⟨integrable_finsetSum _ fun a _ => i3 a, ?_⟩
  rw [integral_finsetSum _ fun a _ => i3 a]
  have o (a : n) : ∫ x : n × r → ℝ, ∑ α, ∑ β, B α β * (x (a, α) * x (a, β)) ∂gauss (n × r) = B.trace := by
    rw [integral_finsetSum _ fun α _ => i2 a α]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun β _ => i1 a α β, diag_apply, Finset.sum_eq_single α]
    · rw [integral_const_mul, v, one_apply_eq, mul_one]
    · intro β _ hβ
      rw [integral_const_mul, v, one_apply_ne, mul_zero]
      exact fun h => hβ (Prod.ext_iff.mp h).2.symm
    · simp
  simp only [o, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hB, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
end Projection.Gibbs
#print axioms Projection.Gibbs.value_quad_le
#print axioms Projection.Gibbs.frm_mean
