import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Matrix.Order

/-! Adapted from the Empty bands companion by the same author.
Gram square roots enter only through the displayed identities. -/
noncomputable section
namespace Multi.Patch
open Matrix
variable {n d k m r : ℕ}
abbrev Mat (n r : ℕ) := Matrix (Fin n) (Fin r) ℝ
def gram (X : Mat n r) := Xᵀ * X
def Frame (Q : Mat d r) := gram Q = 1
def tangent (Q G : Mat d r) := G - Q * (Qᵀ * G)

theorem orthogonal {Q : Mat d r} (h : Frame Q) (G : Mat d r) :
    Qᵀ * tangent Q G = 0 := by
  change Qᵀ * Q = 1 at h
  rw [tangent,Matrix.mul_sub,← Matrix.mul_assoc Qᵀ Q,h,Matrix.one_mul,sub_self]

theorem tangent_gram {Q : Mat d r} (h : Frame Q) (G : Mat d r) :
    gram (tangent Q G) + gram (Qᵀ * G) = gram G := by
  have hq := orthogonal h G
  have hqt : (tangent Q G)ᵀ * Q = 0 := by
    simpa using congrArg Matrix.transpose hq
  calc
    _ = (tangent Q G)ᵀ * G + gram (Qᵀ * G) := by
      unfold gram
      congr 1
      rw [show (tangent Q G)ᵀ * tangent Q G =
        (tangent Q G)ᵀ * (G - Q * (Qᵀ * G)) from rfl,
        Matrix.mul_sub, ← Matrix.mul_assoc, hqt, Matrix.zero_mul, sub_zero]
    _ = _ := by
      simp only [gram,tangent,transpose_sub,transpose_mul,Matrix.sub_mul,
        Matrix.mul_assoc,sub_add_cancel]

theorem retract {Q : Mat d r} (h : Frame Q) (G : Mat d r) (t : ℝ)
    (R : Mat r r) (root : Rᵀ * (1 + (t*t) • gram (tangent Q G)) * R = 1) :
    Frame ((Q - t • tangent Q G) * R) := by
  let H := tangent Q G
  have hq : Qᵀ * H = 0 := orthogonal h G
  have hqt : Hᵀ * Q = 0 := by simpa using congrArg Matrix.transpose hq
  change Qᵀ * Q = 1 at h
  have gi : gram (Q - t • H) = 1 + (t*t) • gram H := by
    simp only [gram,transpose_sub,transpose_smul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.smul_mul,Matrix.mul_smul,h,hq,hqt,smul_zero,sub_zero,zero_sub,
      smul_neg,sub_neg_eq_add,smul_smul]
  change Rᵀ * (1 + (t*t) • gram H) * R = 1 at root
  rw [← gi] at root
  simpa only [Frame,gram,transpose_mul,Matrix.mul_assoc,H] using root

end Multi.Patch
#print axioms Multi.Patch.orthogonal
#print axioms Multi.Patch.tangent_gram
#print axioms Multi.Patch.retract
