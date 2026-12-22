import Tinted
import Bands.Success
/-! The correction steps with targets that depend on the seed of the procedure. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
noncomputable section
namespace Band
open Access Access.Exposure
variable {Ω : Type*} [MeasurableSpace Ω] {n d r : ℕ}

/-- Run `P` for `m` rounds, choose targets from the seed and the projected rows, and correct. -/
def pursue (P : Procedure Ω n d r r) (m : ℕ) {T : Ω → Mat n r → Mat n r} (hT : Measurable fun x : Ω × Mat n r => T x.1 x.2)
    (b γ : ℝ) (k : ℕ) : Procedure Ω n d r r where
  forward j h := if j < m then P.forward j h else frameAt P m γ (j - m) h
  backward j h := if j < m then P.backward j h else ask b ((√n)⁻¹ • T h.1 (h.2.1 m)) ((√n)⁻¹ • h.2.1 j)
  frame := frameAt P m γ k
  forward_meas j := by
    by_cases h : j < m
    · simp only [h, if_true]; exact P.forward_meas j
    · simp only [h, if_false]; exact frameAt_meas P m γ _
  backward_meas j := by
    by_cases h : j < m
    · simp only [h, if_true]; exact P.backward_meas j
    · simp only [h, if_false]
      have h1 : ∀ l, Measurable fun h : Ω × Reply n d r => h.2.1 l := fun l =>
        (measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)
      exact measurable_resid (measurable_msub (measurable_smulm (h1 j) _)
        (measurable_smulm (hT.comp (measurable_fst.prodMk (h1 m))) _)) b
  frame_meas := frameAt_meas P m γ k
  orth := frameAt_frame P m γ k

lemma frameAt_fix (P : Procedure Ω n d r r) (m : ℕ) (γ : ℝ) (ω : Ω) (i : ℕ) (h : Unit × Reply n d r) :
    frameAt (P.fix ω) m γ i h = frameAt P m γ i (ω, h.2) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change fix γ (frameAt (P.fix ω) m γ i h) _ = fix γ (frameAt P m γ i (ω, h.2)) _
    rw [ih]

lemma procedure_eq {Ω' : Type*} [MeasurableSpace Ω'] {w : ℕ} {P Q : Procedure Ω' n d w r} (h1 : P.forward = Q.forward) (h2 : P.backward = Q.backward)
    (h3 : P.frame = Q.frame) : P = Q := by
  cases P; cases Q; subst h1; subst h2; subst h3; rfl

lemma pursue_fix (P : Procedure Ω n d r r) (m : ℕ) {T : Ω → Mat n r → Mat n r} (hT : Measurable fun x : Ω × Mat n r => T x.1 x.2)
    (b γ : ℝ) (k : ℕ) (ω : Ω) : (pursue P m hT b γ k).fix ω = follow (P.fix ω) m (T := T ω) (hT.comp measurable_prodMk_left) b γ k := by
  refine procedure_eq (funext fun j => funext fun h => ?_) (funext fun j => funext fun h => ?_) (funext fun h => (frameAt_fix P m γ ω k h).symm)
  · change (if j < m then P.forward j (ω, h.2) else frameAt P m γ (j - m) (ω, h.2)) = if j < m then P.forward j (ω, h.2) else frameAt (P.fix ω) m γ (j - m) h
    rw [frameAt_fix]
  · rfl

/-- The procedure returns the corrected frame. -/
theorem pursue_output (P : Procedure Ω n d r r) (m : ℕ) {T : Ω → Mat n r → Mat n r} (hT : Measurable fun x : Ω × Mat n r => T x.1 x.2)
    (a γ : ℝ) (k : ℕ) (ω : Ω) (X : Mat n d) : (pursue P m hT (a / √n) γ k).output (m + k) ω X =
      correct X (T ω (X * P.output m ω X)) a γ (P.output m ω X) k := by
  have fo (Q : Procedure Ω n d r r) (j : ℕ) : (Q.fix ω).output j () X = Q.output j ω X := by
    change Q.frame (ω, (Q.fix ω).replies () X j) = Q.frame (ω, Q.replies ω X j)
    rw [Q.fix_replies]
  rw [← fo, pursue_fix, follow_output, fo]
end Band
#print axioms Band.pursue_output
