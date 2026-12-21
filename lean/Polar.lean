import Descent
/-! Construct the positive inverse square root. No normalization
identity is required of the user of the iteration. -/
noncomputable section
namespace Multi.Patch
open Matrix
open scoped MatrixOrder
variable {d r : ℕ}

def normalizer (A : Mat r r) : Mat r r := (CFC.sqrt A)⁻¹

theorem normalizes {A : Mat r r} (ha : A.PosDef) :
    (normalizer A)ᵀ * A * normalizer A = 1 := by
  let R := CFC.sqrt A
  have hh : R*R=A := CFC.sqrt_mul_sqrt_self A ha.posSemidef.nonneg
  have hu : IsUnit R := (IsUnit.mul_iff.mp (hh.symm ▸ ha.isUnit : IsUnit (R*R))).1
  have hd := (isUnit_iff_isUnit_det R).mp hu
  have hsym : Rᵀ=R := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  change R⁻¹ᵀ * A * R⁻¹ = 1
  rw [transpose_nonsing_inv,hsym,← hh,← Matrix.mul_assoc,nonsing_inv_mul R hd,
      Matrix.one_mul,mul_nonsing_inv R hd]

def next (Q G : Mat d r) (t : ℝ) : Mat d r :=
  (Q - t • tangent Q G) * normalizer (1+(t*t) • gram (tangent Q G))

theorem frame_next {Q : Mat d r} (h : Frame Q) (G : Mat d r) (t : ℝ) :
    Frame (next Q G t) := by
  apply retract h
  have hp : (gram (tangent Q G)).PosSemidef := by
    simpa [gram] using posSemidef_conjTranspose_mul_self (tangent Q G)
  exact normalizes (PosDef.one.add_posSemidef (hp.smul (mul_self_nonneg t)))

theorem frames (Q G : ℕ → Mat d r) (t : ℝ)
    (start : Frame (Q 0)) (step : ∀ i, Q (i+1) = next (Q i) (G i) t) :
    ∀ i, Frame (Q i) := by
  intro i
  induction i with
  | zero => exact start
  | succ j h => rw [step]; exact frame_next h _ _

end Multi.Patch
#print axioms Multi.Patch.normalizes
#print axioms Multi.Patch.frame_next
#print axioms Multi.Patch.frames
