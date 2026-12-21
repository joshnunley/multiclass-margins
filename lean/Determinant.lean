import Polar
import Overlap
/-! Logarithmic Hadamard bound for positive definite real matrices,
including change to a nonorthogonal basis of facet normals. -/
noncomputable section
namespace Multi.Rare
open Matrix Real Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ}

theorem logtrace (h : A.PosDef) : log A.det ≤ A.trace-Fintype.card ι := by
  have g := h.isHermitian
  rw [g.det_eq_prod_eigenvalues,g.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => (h.eigenvalues_pos i).ne')]
  have hs := Finset.sum_le_sum (s:=univ) fun i _ => log_le_sub_one_of_pos (h.eigenvalues_pos i)
  simpa [sum_sub_distrib] using hs

theorem change_basis (h : A.PosDef) (hb : IsUnit B) :
    (Bᵀ * A * B).PosDef ∧
    log (Bᵀ*A*B).det = 2*log B.det+log A.det := by
  have hu := ((isUnit_iff_isUnit_det B).mp hb).ne_zero
  have ha := h.det_pos.ne'
  constructor
  · simpa using h.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hb)
  · rw [det_mul,det_mul,det_transpose,log_mul (mul_ne_zero hu ha) hu,log_mul hu ha]
    ring

theorem hadamard (h : A.PosDef) : log A.det ≤ ∑ i, log (A i i) := by
  let f := fun i => (√(A i i))⁻¹
  let B := diagonal f
  have hp (i) : 0 < A i i := h.diag_pos
  have hf (i) : 0 < f i := inv_pos.mpr (sqrt_pos_of_pos (hp i))
  have hu : IsUnit B := (PosDef.diagonal hf).isUnit
  obtain ⟨g,he⟩ := change_basis h hu
  have ht : (Bᵀ * A * B).trace = Fintype.card ι := by
    have hdiag (i) : (Bᵀ*A*B) i i = 1 := by
      unfold B
      rw [diagonal_transpose,mul_diagonal,diagonal_mul]
      unfold f
      have hr := sqrt_pos_of_pos (hp i)
      field_simp
      exact (sq_sqrt (hp i).le).symm
    simp [Matrix.trace,diag_apply,hdiag]
  have hs : 2*log B.det = -(∑ i, log (A i i)) := by
    rw [show B = diagonal f from rfl,det_diagonal,log_prod (fun i _ => (hf i).ne'),
      mul_sum,← sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [log_inv,log_sqrt (hp i).le]
    ring
  linarith [logtrace g]

end Multi.Rare
#print axioms Multi.Rare.logtrace
#print axioms Multi.Rare.change_basis
#print axioms Multi.Rare.hadamard
