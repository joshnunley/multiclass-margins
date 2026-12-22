import Pursuit.Flat
import Pursuit.Fit
import Pursuit.Push
/-! Feedback controls that reach the recursion of a schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- The recursion from the step `k` on. -/
def togo (lam : ℕ → ℝ) (a : ℕ → Mt r) (n m k : ℕ) (f : Ev r → ℝ) : Ev r → ℝ :=
  chain ((List.range' k (m * n - k)).map (fineStep lam a n)) f

theorem togo_step {lam : ℕ → ℝ} {a : ℕ → Mt r} {n m k : ℕ} (hk : k < m * n) (f : Ev r → ℝ) (x : Ev r) :
    togo lam a n m k f x = lm (lam (k / n)) (gau ((1 / n : ℝ) • a (k / n))) fun g => togo lam a n m (k + 1) f (x + g) := by
  rw [togo, show m * n - k = (m * n - (k + 1)) + 1 by omega, List.range'_succ, List.map_cons, chain]; rfl

theorem togo_last (lam : ℕ → ℝ) (a : ℕ → Mt r) (n m : ℕ) (f : Ev r → ℝ) : togo lam a n m (m * n) f = f := by
  rw [togo, Nat.sub_self]; rfl

theorem togo_zero (lam : ℕ → ℝ) (a : ℕ → Mt r) (n m : ℕ) (f : Ev r → ℝ) : togo lam a n m 0 f = chain (fineSteps lam a n m) f := by
  rw [togo, Nat.sub_zero, fineSteps, List.range_eq_range']

variable {A : Type*} [MeasurableSpace A] {lam : ℕ → ℝ} {a : ℕ → Mt r} {L B : ℝ} {f : A → Ev r → ℝ}

theorem togo_meas (hl : ∀ j, 0 ≤ lam j) (hf : Measurable (Function.uncurry f)) (n m k : ℕ) :
    Measurable (Function.uncurry fun θ => togo lam a n m k (f θ)) := chain_meas hf (fine_good hl a n _)

theorem togo_tame (hl : ∀ j, 0 ≤ lam j) {f : Ev r → ℝ} (hf : Tame L B f) (n m k : ℕ) : Tame L B (togo lam a n m k f) :=
  chain_tame hf (fine_good hl a n _)

/-- What is left of a segment after `i` steps. -/
def left (n i : ℕ) : ℝ := ((n - i - 1 + 1 : ℕ) : ℝ) * (1 / n)

/-- Within a segment the recursion is one step. -/
theorem togo_segment (hl : ∀ j, 0 ≤ lam j) (ha : ∀ j, (a j).PosSemidef) {f : Ev r → ℝ} (hf : Tame L B f) {n m j i : ℕ}
    (hj : j < m) (hi : i < n) :
      togo lam a n m (j * n + i) f = fun x => lm (lam j) (gau (left n i • a j)) fun g => togo lam a n m ((j + 1) * n) f (x + g) := by
  have hn : 0 < n := by omega
  have h0 : (j + 1) * n ≤ m * n := Nat.mul_le_mul_right n hj
  have h1 : (j + 1) * n = j * n + n := by ring
  have h2 : (List.range' (j * n + i) (n - i)).map (fineStep lam a n) =
      List.replicate (n - i - 1 + 1) (lam j, gau ((1 / n : ℝ) • a j)) := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp; omega, fun s hs => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hs
    rw [List.mem_range'_1] at hp
    have : p / n = j := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [fineStep, this]
  have h3 : togo lam a n m (j * n + i) f = chain ((List.range' (j * n + i) (n - i)).map (fineStep lam a n))
      (togo lam a n m ((j + 1) * n) f) := by
    rw [togo, togo, ← chain_append, ← List.map_append]
    congr 2
    rw [show m * n - (j * n + i) = (n - i) + (m * n - (j + 1) * n) by omega, ← List.range'_append_1]
    congr 2; omega
  rw [h3, h2, chain_rep (by positivity) (ha j) (togo_tame hl hf n m _)]
  rfl

/-- **Gradients of the recursion, with bounds that do not depend on the grid.** -/
theorem togo_flat (hl : ∀ j, 0 ≤ lam j) (ha : ∀ j, (a j).PosSemidef) (hf : Measurable (Function.uncurry f))
    (ht : ∀ θ, Tame L B (f θ)) {L' M : ℝ} {d : A → Ev r → Ev r} (hd : Measurable (Function.uncurry d))
    (h : ∀ θ, Flat L' M (f θ) (d θ)) (m : ℕ) : ∀ c ≤ m, ∃ M', M ≤ M' ∧ ∀ n, 0 < n → ∀ k, (m - c) * n ≤ k → k ≤ m * n →
      ∃ e : A → Ev r → Ev r, Measurable (Function.uncurry e) ∧ ∀ θ, Flat L' M' (togo lam a n m k (f θ)) (e θ) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨M, le_rfl, fun n _ k h1 h2 => ⟨d, hd, fun θ => ?_⟩⟩
    rw [Nat.sub_zero] at h1
    rw [le_antisymm h2 h1, togo_last]; exact h θ
  | succ c ih =>
    intro hc
    obtain ⟨M', hM, ih⟩ := ih (by omega)
    have hp : 0 ≤ lam (m - (c + 1)) * L' ^ 2 / 2 := by have := hl (m - (c + 1)); positivity
    refine ⟨M' + lam (m - (c + 1)) * L' ^ 2 / 2, by linarith, fun n hn k h1 h2 => ?_⟩
    rcases le_or_gt ((m - c) * n) k with hk | hk
    · obtain ⟨e, he, h3⟩ := ih n hn k hk h2
      exact ⟨e, he, fun θ => (h3 θ).mono le_rfl (by linarith)⟩
    · obtain ⟨j, hj⟩ : ∃ j, j = m - (c + 1) := ⟨_, rfl⟩
      rw [← hj] at h1 ⊢
      have hj' : m - c = j + 1 := by omega
      rw [hj'] at hk ih
      have hjm : j < m := by omega
      have h4 : (j + 1) * n = j * n + n := by ring
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h1
      have hi : i < n := by omega
      obtain ⟨e, he, h3⟩ := ih n hn ((j + 1) * n) le_rfl (Nat.mul_le_mul_right n hjm)
      refine ⟨fun θ => stepGrad (lam j) (gau (left n i • a j)) (togo lam a n m ((j + 1) * n) (f θ)) (e θ), ?_, fun θ => ?_⟩
      · exact stepGrad_meas (togo_meas hl hf n m _) he
      · rw [togo_segment hl ha (ht θ) hjm hi]
        have h5 : Measurable (e θ) := he.comp measurable_prodMk_left
        exact (h3 θ).step (hl j) (fun x => (togo_tame hl (ht θ) n m _).bdd_shift x) h5
end Projection.Law
#print axioms Projection.Law.togo_flat
