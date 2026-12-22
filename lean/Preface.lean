import Ledger
import Access.Confine
/-! A procedure whose seed carries the labels can ask for their indicators first. This changes
neither its later requests nor its output, and makes the labels known from the start. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Reply)
open Access.Exposure
variable {Ω : Type*} [MeasurableSpace Ω] {n d w r : ℕ}

/-- Add columns of zeros. -/
def widen {e : ℕ} (c : ℕ) (V : Matrix (Fin e) (Fin w) ℝ) : Matrix (Fin e) (Fin (w + c)) ℝ := fun a i => if h : i.1 < w then V a ⟨i, h⟩ else 0
/-- The first columns. -/
def narrow {e c : ℕ} (V : Matrix (Fin e) (Fin (w + c)) ℝ) : Matrix (Fin e) (Fin w) ℝ := fun a i => V a (Fin.castAdd c i)

theorem narrow_widen {e c : ℕ} (V : Matrix (Fin e) (Fin w) ℝ) : narrow (widen c V) = V := by
  funext a i; simp [narrow, widen]
theorem narrow_mul {e f c : ℕ} (X : Matrix (Fin e) (Fin f) ℝ) (V : Matrix (Fin f) (Fin (w + c)) ℝ) : narrow (X * V) = X * narrow V := by
  funext a i; simp [narrow, Matrix.mul_apply]
theorem widen_meas {e : ℕ} (c : ℕ) : Measurable (widen c : Matrix (Fin e) (Fin w) ℝ → Matrix (Fin e) (Fin (w + c)) ℝ) := by
  refine measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => ?_
  unfold widen
  split_ifs
  · exact (measurable_pi_apply _).comp (measurable_pi_apply a)
  · exact measurable_const

/-- Forget the first round and the added columns. -/
def later {c : ℕ} (h : Reply n d (w + c)) : Reply n d w := (fun j => narrow (h.1 (j + 1)), fun j => narrow (h.2 (j + 1)))

theorem later_meas {c : ℕ} : Measurable (later : Reply n d (w + c) → Reply n d w) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => ?_)
    (measurable_pi_iff.2 fun j => measurable_pi_iff.2 fun a => measurable_pi_iff.2 fun i => ?_)
  · exact (measurable_pi_apply (Fin.castAdd c i)).comp ((measurable_pi_apply a).comp ((measurable_pi_apply (j + 1)).comp measurable_fst))
  · exact (measurable_pi_apply (Fin.castAdd c i)).comp ((measurable_pi_apply a).comp ((measurable_pi_apply (j + 1)).comp measurable_snd))

theorem later_ahead {c : ℕ} (h : Reply n d (w + c)) (j : ℕ) (M : Matrix (Fin n) (Fin (w + c)) ℝ) :
    later (Function.update h.1 (j + 1) M, h.2) = (Function.update (later h).1 j (narrow M), (later h).2) := by
  refine Prod.ext (funext fun i => ?_) rfl
  by_cases hi : i = j
  · subst hi; simp [later]
  · have hi' : i + 1 ≠ j + 1 := by omega
    simp only [later, Function.update_of_ne hi, Function.update_of_ne hi']

theorem later_behind {c : ℕ} (h : Reply n d (w + c)) (j : ℕ) (M : Matrix (Fin d) (Fin (w + c)) ℝ) :
    later (h.1, Function.update h.2 (j + 1) M) = ((later h).1, Function.update (later h).2 j (narrow M)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases hi : i = j
  · subst hi; simp [later]
  · have hi' : i + 1 ≠ j + 1 := by omega
    simp only [later, Function.update_of_ne hi, Function.update_of_ne hi']

variable (P : Procedure Ω n d w r) {ℓ : Ω → Fin n → Fin (r + 1)} (hℓ : Measurable ℓ)

/-- The indicators of the labels, after columns of zeros. -/
def flags (w : ℕ) (l : Fin n → Fin (r + 1)) : Matrix (Fin n) (Fin (w + (r + 1))) ℝ := fun a i => if i.1 = w + (l a).1 then 1 else 0

/-- The procedure that first asks for the indicators of the labels. -/
def preface : Procedure Ω n d (w + (r + 1)) r where
  forward j x := match j with
    | 0 => 0
    | j + 1 => widen (r + 1) (P.forward j (x.1, later x.2))
  backward j x := match j with
    | 0 => flags w (ℓ x.1)
    | j + 1 => widen (r + 1) (P.backward j (x.1, later x.2))
  frame x := P.frame (x.1, later x.2)
  forward_meas j := match j with
    | 0 => measurable_const
    | j + 1 => (widen_meas _).comp ((P.forward_meas j).comp (measurable_fst.prodMk (later_meas.comp measurable_snd)))
  backward_meas j := match j with
    | 0 => (measurable_of_countable (flags w)).comp (hℓ.comp measurable_fst)
    | j + 1 => (widen_meas _).comp ((P.backward_meas j).comp (measurable_fst.prodMk (later_meas.comp measurable_snd)))
  frame_meas := P.frame_meas.comp (measurable_fst.prodMk (later_meas.comp measurable_snd))
  orth _ := P.orth _

theorem preface_replies (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) (j : ℕ) : later ((preface P hℓ).replies ω X (j + 1)) = P.replies ω X j := by
  induction j with
  | zero =>
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h : ((preface P hℓ).replies ω X 1).1 (i + 1) = 0 := rfl
      change narrow (((preface P hℓ).replies ω X 1).1 (i + 1)) = 0
      rw [h]; rfl
    · have h : ((preface P hℓ).replies ω X 1).2 (i + 1) = 0 := rfl
      change narrow (((preface P hℓ).replies ω X 1).2 (i + 1)) = 0
      rw [h]; rfl
  | succ j ih =>
    have h1 : later ((preface P hℓ).half ω X (j + 1)) = P.half ω X j := by
      rw [Procedure.half, Procedure.half, Procedure.ahead, Procedure.ahead, later_ahead, narrow_mul, ih]
      congr 3
      change narrow (widen (r + 1) (P.forward j (ω, later ((preface P hℓ).replies ω X (j + 1))))) = _
      rw [narrow_widen, ih]
    change later ((preface P hℓ).behind (j + 1) ω X ((preface P hℓ).half ω X (j + 1))) = P.behind j ω X (P.half ω X j)
    rw [Procedure.behind, Procedure.behind, later_behind, narrow_mul, h1]
    congr 3
    change narrow (widen (r + 1) (P.backward j (ω, later ((preface P hℓ).half ω X (j + 1))))) = _
    rw [narrow_widen, h1]

/-- **Asking for the labels does not change the output.** -/
theorem preface_output (m : ℕ) (ω : Ω) (X : Matrix (Fin n) (Fin d) ℝ) : (preface P hℓ).output (m + 1) ω X = P.output m ω X := by
  change P.frame (ω, later ((preface P hℓ).replies ω X (m + 1))) = _
  rw [preface_replies]; rfl

/-- Requests that do not depend on the replies have known directions. -/
theorem known_fixed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (q : ℕ → Query ι κ) {K : ℕ}
    (h : ∀ k < K, (q k).back = true → ∀ s s', (q k).y s = (q k).y s') : Known q 0 K := fun ξ ζ _ k => by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rw [lft, lft, Query.left, Query.left]
    split_ifs with hb
    · have hA : (sim q ξ k).1 = (sim q ζ k).1 := by
        rw [sim_A, sim_A]
        exact Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl) ((Finset.mem_range.1 hl).trans hk)]
      rw [hA, h k hk hb]
    · rfl

/-- The number of requests until the labels are known. -/
def opening (P : Procedure Ω n d w r) : ℕ := P.width + w

variable (m : ℕ) (ω : Ω)

theorem preface_known : Known ((preface P hℓ).machine (m + 1) ω) 0 (opening (preface P hℓ)) := by
  refine known_fixed _ fun k hk hb s s' => ?_
  set R := preface P hℓ with hR
  have hW : R.width = 2 * (w + (r + 1)) + r := rfl
  have hk' : k < R.width + (w + (r + 1)) := hk
  rcases lt_or_ge k R.width with h1 | h1
  · have h2 := R.machine_eq (m + 1) ω 0 h1
    rw [zero_mul, zero_add] at h2
    rw [h2] at hb
    simp [Procedure.request] at hb
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
    have h2 := R.machine_eq (m + 1) ω 1 (i := i) (by omega)
    rw [one_mul] at h2
    rw [h2]; rfl

theorem preface_span (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (l : Fin (r + 1)) :
    (sim ((preface P hℓ).machine (m + 1) ω) ξ (opening (preface P hℓ))).1 *ᵥ (fun a => if ℓ ω a = l then (1:ℝ) else 0) = fun a => if ℓ ω a = l then (1:ℝ) else 0 := by
  set R := preface P hℓ with hR
  have hW : R.width = 2 * (w + (r + 1)) + r := rfl
  have hl := l.2
  have h2 := R.machine_eq (m + 1) ω 1 (i := w + l.1) (by omega)
  rw [one_mul] at h2
  have h3 := asked_left (R.machine (m + 1) ω) ξ (l := R.width + (w + l.1)) (k := opening R) (by unfold opening; omega)
    (by rw [h2]; simp only [Procedure.request, decide_eq_true_eq]; omega)
  have h4 (s : State (Fin n) (Fin d)) : (R.machine (m + 1) ω (R.width + (w + l.1))).y s = fun a => if ℓ ω a = l then (1:ℝ) else 0 := by
    rw [h2]
    funext a
    have h5 : w + l.1 < w + (r + 1) := by omega
    simp only [Procedure.request, dif_pos h5]
    change (if w + l.1 = w + (ℓ ω a).1 then (1:ℝ) else 0) = _
    refine if_congr ⟨fun h => Fin.ext (by omega), fun h => by rw [h]⟩ rfl rfl
  rw [h4] at h3
  exact h3

/-- An event of the run of a procedure that needs a bad transcript is rare. -/
theorem run_event {w : ℕ} (P : Procedure Ω n d w r) (m : ℕ) (ω : Ω) {τ : ℝ} {E : Set (Matrix (Fin n) (Fin d) ℝ)} (hE : MeasurableSet E)
    (h : ∀ ξ X, Good (P.machine m ω) (P.total m) τ ξ → fill (sim (P.machine m ω) ξ (P.total m)) X ∉ E) :
    gmat (Fin n) (Fin d) E ≤ noise (Fin n) (Fin d) {ξ | ¬Good (P.machine m ω) (P.total m) τ ξ} := by
  have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' E)) (run_joint (P.machine m ω) (P.total m))
  rw [Measure.map_apply (by fun_prop) (measurable_snd hE), Measure.map_apply (by fun_prop) (measurable_snd hE)] at h1
  refine (le_of_eq h1).trans ?_
  calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) ({ξ | ¬Good (P.machine m ω) (P.total m) τ ξ} ×ˢ Set.univ) :=
        measure_mono fun x hx => ⟨fun hG => h x.1 x.2 hG hx, Set.mem_univ _⟩
    _ = _ := by rw [Measure.prod_prod, measure_univ, mul_one]
end Multi
#print axioms Multi.preface_output
#print axioms Multi.preface_known
#print axioms Multi.preface_span
#print axioms Multi.run_event
