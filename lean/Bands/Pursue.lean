import Bands.RowCorrection
import Access.Theorems

/-! A procedure followed by the correction steps is again a procedure of the same width. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section measurability
variable {α : Type*} [MeasurableSpace α] {l m n d r : ℕ}

lemma measurable_smulm {f : α → Matrix (Fin l) (Fin m) ℝ} (hf : Measurable f) (c : ℝ) :
    Measurable fun x => c • f x :=
  measurable_matrix fun i j => (measurable_entry hf i j).const_mul c

lemma measurable_det {f : α → Matrix (Fin m) (Fin m) ℝ} (hf : Measurable f) :
    Measurable fun x => (f x).det := by
  simp only [Matrix.det_apply]
  refine Finset.measurable_fun_sum _ fun σ _ => ?_
  have h : Measurable fun x => ∏ i, f x (σ i) i :=
    Finset.measurable_fun_prod _ fun i _ => measurable_entry hf _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1]
  · simpa using h
  · simpa using h

lemma measurable_minv {f : α → Matrix (Fin m) (Fin m) ℝ} (hf : Measurable f) :
    Measurable fun x => (f x)⁻¹ := by
  refine measurable_matrix fun i j => ?_
  have h1 : ∀ x, (f x)⁻¹ i j = ((f x).det)⁻¹ * ((f x).updateRow j (Pi.single i 1)).det := by
    intro x
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul]
  simp_rw [h1]
  refine (measurable_det hf).inv.mul (measurable_det (measurable_matrix fun a b => ?_))
  by_cases h : a = j
  · subst h; simp only [Matrix.updateRow_self]; exact measurable_const
  · simp only [Matrix.updateRow_ne h]; exact measurable_entry hf a b

lemma measurable_resid {f : α → Mat n r} (hf : Measurable f) (τ : ℝ) :
    Measurable fun x => resid τ (f x) := by
  refine measurable_matrix fun i j => ?_
  have h : Measurable fun x => ∑ k, f x i k ^ 2 :=
    Finset.measurable_fun_sum _ fun k _ => (measurable_entry hf i k).pow_const 2
  have h1 : Measurable fun x => max 0 (1 - τ / √(∑ k, f x i k ^ 2)) :=
    measurable_const.max (measurable_const.sub (measurable_const.div h.sqrt))
  exact h1.mul (measurable_entry hf i j)

lemma measurable_fix {f g : α → Mat d r} (hf : Measurable f) (hg : Measurable g) (γ : ℝ) :
    Measurable fun x => fix γ (f x) (g x) := by
  have h1 : Measurable fun x => tangent (f x) (g x) := by unfold tangent; fun_prop
  have h2 : Measurable fun x => (γ ^ 2 / 4) • gram (tangent (f x) (g x)) := by
    refine measurable_smulm ?_ _; unfold gram; fun_prop
  unfold fix move
  exact measurable_mmul (measurable_msub (measurable_mmul hf (measurable_msub measurable_const h2))
    (measurable_smulm h1 γ)) (measurable_minv (measurable_madd measurable_const h2))

end measurability

lemma fix_frame {d r : ℕ} {Q : Mat d r} (hQ : Frame Q) (G : Mat d r) (γ : ℝ) :
    Frame (fix γ Q G) := by
  refine move_frame γ hQ ?_
  have h : Qᵀ * Q = 1 := hQ
  rw [tangent, Matrix.mul_sub, ← Matrix.mul_assoc, h, Matrix.one_mul, sub_self]

variable {Ω : Type*} [MeasurableSpace Ω] {n d r : ℕ}

/-- Forget the replies of round `m` and later. -/
def recent (m : ℕ) (h : Reply n d r) : Reply n d r :=
  (fun j => if j < m then h.1 j else 0, fun j => if j < m then h.2 j else 0)

lemma measurable_recent (m : ℕ) : Measurable (recent m : Reply n d r → Reply n d r) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (measurable_pi_iff.2 fun j => ?_)
  · by_cases h : j < m
    · simp only [h, if_true]; exact (measurable_pi_apply j).comp measurable_fst
    · simp only [h, if_false]; exact measurable_const
  · by_cases h : j < m
    · simp only [h, if_true]; exact (measurable_pi_apply j).comp measurable_snd
    · simp only [h, if_false]; exact measurable_const

/-- The frame after `i` corrections, from the replies. -/
def frameAt (P : Procedure Ω n d r r) (m : ℕ) (γ : ℝ) : ℕ → Ω × Reply n d r → Mat d r
  | 0 => fun h => P.frame (h.1, recent m h.2)
  | i + 1 => fun h => fix γ (frameAt P m γ i h) ((√n)⁻¹ • h.2.2 (m + i))

lemma frameAt_meas (P : Procedure Ω n d r r) (m : ℕ) (γ : ℝ) (i : ℕ) :
    Measurable (frameAt P m γ i) := by
  induction i with
  | zero =>
    exact P.frame_meas.comp (measurable_fst.prodMk ((measurable_recent m).comp measurable_snd))
  | succ i ih =>
    have h : Measurable fun h : Ω × Reply n d r => h.2.2 (m + i) :=
      (measurable_pi_apply (m + i)).comp (measurable_snd.comp measurable_snd)
    exact measurable_fix ih (measurable_smulm h _) γ

lemma frameAt_frame (P : Procedure Ω n d r r) (m : ℕ) (γ : ℝ) (i : ℕ) (h : Ω × Reply n d r) :
    Frame (frameAt P m γ i h) := by
  induction i with
  | zero => exact P.orth _
  | succ i ih => exact fix_frame ih _ _

/-- Run `P` for `m` rounds, choose targets from the projected rows by the map `T`, and correct. -/
def follow (P : Procedure Ω n d r r) (m : ℕ) {T : Mat n r → Mat n r} (hT : Measurable T)
    (b γ : ℝ) (k : ℕ) : Procedure Ω n d r r where
  forward j h := if j < m then P.forward j h else frameAt P m γ (j - m) h
  backward j h := if j < m then P.backward j h else
    ask b ((√n)⁻¹ • T (h.2.1 m)) ((√n)⁻¹ • h.2.1 j)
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
        (measurable_smulm (hT.comp (h1 m)) _)) b
  frame_meas := frameAt_meas P m γ k
  orth := frameAt_frame P m γ k

lemma replies_late (P : Procedure Ω n d r r) (ω : Ω) (X : Mat n d) (m : ℕ) :
    ∀ j, m ≤ j → (P.replies ω X m).1 j = 0 ∧ (P.replies ω X m).2 j = 0 := by
  induction m with
  | zero => intro j _; exact ⟨rfl, rfl⟩
  | succ m ih =>
    intro j hj
    have h := ih j (by omega)
    simp only [Procedure.replies, Procedure.behind, Procedure.ahead]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h

lemma recent_replies (P : Procedure Ω n d r r) (ω : Ω) (X : Mat n d) (m : ℕ) :
    recent m (P.replies ω X m) = P.replies ω X m := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · by_cases h : j < m
    · simp [recent, h]
    · simp [recent, h, (replies_late P ω X m j (not_lt.1 h)).1]
  · by_cases h : j < m
    · simp [recent, h]
    · simp [recent, h, (replies_late P ω X m j (not_lt.1 h)).2]

lemma recent_update {m j : ℕ} (hj : m ≤ j) (h : Reply n d r) (F : Mat n r) (G : Mat d r) :
    recent m (Function.update h.1 j F, Function.update h.2 j G) = recent m h := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
  · by_cases hi : i < m
    · simp [recent, hi, Function.update_of_ne (show i ≠ j by omega)]
    · simp [recent, hi]

section run
variable (P : Procedure Ω n d r r) (m : ℕ) {T : Mat n r → Mat n r} (hT : Measurable T) (a γ : ℝ)
  (k : ℕ) (ω : Ω) (X : Mat n d)

lemma follow_replies {j : ℕ} (hj : j ≤ m) :
    (follow P m hT (a / √n) γ k).replies ω X j = P.replies ω X j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 : j < m := hj
    set S := follow P m hT (a / √n) γ k with hS
    have e1 : S.forward j = P.forward j := by funext h; simp only [hS, follow, h1, if_true]
    have e2 : S.backward j = P.backward j := by funext h; simp only [hS, follow, h1, if_true]
    simp only [Procedure.replies, Procedure.behind, Procedure.ahead, ih h1.le, e1, e2]

/-- The state after `i` corrections. -/
structure Trail (i : ℕ) (R : Reply n d r) : Prop where
  old : recent m R = P.replies ω X m
  back : ∀ l < i, R.2 (m + l) = Xᵀ * ask (a / √n) ((√n)⁻¹ • T (X * P.output m ω X))
    ((√n)⁻¹ • (X * correct X (T (X * P.output m ω X)) a γ (P.output m ω X) l))
  first : 0 < i → R.1 m = X * P.output m ω X

variable {P m a γ ω X}

lemma Trail.frame {i : ℕ} {R : Reply n d r} (h : Trail P m (T := T) a γ ω X i R) {l : ℕ}
    (hl : l ≤ i) :
    frameAt P m γ l (ω, R) = correct X (T (X * P.output m ω X)) a γ (P.output m ω X) l := by
  induction l with
  | zero => simp only [frameAt, h.old]; rfl
  | succ l ih =>
    change fix γ (frameAt P m γ l (ω, R)) ((√n)⁻¹ • R.2 (m + l)) = _
    rw [ih (by omega), h.back l hl]
    simp only [correct, patch]
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul]

lemma follow_track (i : ℕ) : Trail P m (T := T) a γ ω X i
    ((follow P m hT (a / √n) γ k).replies ω X (m + i)) := by
  induction i with
  | zero =>
    refine ⟨?_, fun l hl => absurd hl (Nat.not_lt_zero l), fun h => absurd h (lt_irrefl 0)⟩
    rw [Nat.add_zero, follow_replies P m hT a γ k ω X le_rfl, recent_replies]
  | succ i ih =>
    set S := follow P m hT (a / √n) γ k with hS
    set R := S.replies ω X (m + i) with hR
    have hge : ¬ m + i < m := by omega
    have e1 : S.forward (m + i) (ω, R) =
        correct X (T (X * P.output m ω X)) a γ (P.output m ω X) i := by
      simp only [hS, follow, hge, if_false, Nat.add_sub_cancel_left]
      exact ih.frame le_rfl
    set F := X * correct X (T (X * P.output m ω X)) a γ (P.output m ω X) i with hF
    have e2 : S.ahead (m + i) ω X R = (Function.update R.1 (m + i) F, R.2) := by
      rw [Procedure.ahead, e1]
    have hm : (Function.update R.1 (m + i) F) m = X * P.output m ω X := by
      rcases Nat.eq_zero_or_pos i with h | h
      · subst h; simp [hF, correct, patch]
      · rw [Function.update_of_ne (by omega)]; exact ih.first h
    have e3 : S.replies ω X (m + (i + 1)) = (Function.update R.1 (m + i) F,
        Function.update R.2 (m + i) (Xᵀ * ask (a / √n) ((√n)⁻¹ • T (X * P.output m ω X))
          ((√n)⁻¹ • F))) := by
      rw [← Nat.add_assoc, Procedure.replies, ← hR, e2, Procedure.behind]
      have e4 : S.backward (m + i) (ω, (Function.update R.1 (m + i) F, R.2)) =
          ask (a / √n) ((√n)⁻¹ • T (X * P.output m ω X)) ((√n)⁻¹ • F) := by
        simp only [hS, follow, hge, if_false, hm, Function.update_self]
      rw [e4]
    rw [e3]
    refine ⟨?_, fun l hl => ?_, fun _ => hm⟩
    · rw [recent_update (Nat.le_add_right m i)]; exact ih.old
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · change Function.update R.2 (m + i) _ (m + l) = _
        rw [Function.update_of_ne (by omega)]; exact ih.back l h
      · subst h
        change Function.update R.2 (m + l) _ (m + l) = _
        rw [Function.update_self]

/-- The procedure returns the corrected frame. -/
theorem follow_output : (follow P m hT (a / √n) γ k).output (m + k) ω X =
    correct X (T (X * P.output m ω X)) a γ (P.output m ω X) k :=
  (follow_track hT k k).frame le_rfl

end run

end Band
