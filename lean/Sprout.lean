import Access.Seedwise
/-! Rows on the leaves of a tree. The tests of `Access.Arbor.cell_tree` hold with a phase that depends on the row, so they
also hold for rows with labels. The proof of `tree_test` adapts the one in `Access.Arbor`. -/
open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Access (Rows Schedule Cell cut probe incr disp out region)
open Access.Hull Access.Grove Access.Exposure Access.Canopy Access.Lift Access.Timber Access.Arbor
open Access.Steady (avg avg_prod)
variable {m b r n : ℕ} {d : Type} [Fintype d]

/-- Labelled rows on the leaves of a tree with `n` rows on each leaf: the conditions on the rows, and tables in `S` which the
outputs of the leaves approach. -/
structure Grown (u e τ D₀ : ℝ) (T : ℕ → Matrix (Fin r) (Fin r) ℝ) (S : Set (Matrix (Fin n) (Fin r) ℝ)) (x : Leaf m b × Fin n → Rows r (m + 1)) : Prop where
  branch : 0 < b
  sched : Schedule (m + 1) T
  bound : (avg fun p => ‖x p‖ ^ 2) ≤ 6 * r * (m + 1)
  test : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : Fin n → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
    |(avg fun p => Real.cos (θ p.2 + (probe j s t (x p) + (x p).1 j ⬝ᵥ v))) -
      Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2) * avg fun p => Real.cos (θ p.2 + probe j s t (x p))| ≤ τ
  disp : ∀ a : Fin r → ℝ, (avg fun p => (a ⬝ᵥ disp (x p)) ^ 2) ≤ a ⬝ᵥ a
  late : ∀ i < m, ∀ a : Fin r → ℝ, (avg fun p => (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then (x p).2 j else 0) ^ 2) ≤
    a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
  near : ∃ Y : Leaf m b → Matrix (Fin n) (Fin r) ℝ, (∀ α, Y α ∈ S) ∧
    (avg fun p => (out u (x p) - Y p.1 p.2) ⬝ᵥ (out u (x p) - Y p.1 p.2)) ≤ D₀

variable (u : ℝ) (U : Matrix (Site m b × Fin n) (Leaf m b × Fin r) ℝ) (H Q : Matrix d (Leaf m b × Fin r) ℝ)
  (B : ℕ → Matrix (Fin r) (Fin r) ℝ) (ξ : Fin n → Site m b × (Node m b × Fin r) → ℝ) (c : ℝ)

set_option maxHeartbeats 2000000 in
/-- The tests of the rows with a phase for each row, from accurate averages at the nodes. -/
theorem tree_test (hb : 0 < b) (hn : 0 < n) {R : ℕ → Matrix (Fin r) (Fin r) ℝ} {τ : ℝ} (hτ : 0 ≤ τ)
    (htest : ∀ (j : Fin m) (α : Leaf m b) (v : Fin r → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(b : ℂ)⁻¹ * ∑ a : Fin b,
          Complex.exp ((v ⬝ᵥ inc B j (Function.update α j a) (ξ i) : ℝ) * Complex.I) -
          (Real.exp (-(v ⬝ᵥ (qc R m (j.val + 1) - qc R m j.val) *ᵥ v) / 2) : ℂ)‖ ≤ τ)
    (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : Fin n → ℝ) (vv : v ⬝ᵥ v ≤ τ⁻¹) :
    |(avg fun p => Real.cos (θ p.2 + (probe j.val s t (row u U H Q B ξ c p) + (row u U H Q B ξ c p).1 j ⬝ᵥ v))) -
      Real.exp (-(v ⬝ᵥ (sched R m (j.val + 1) - sched R m j.val) *ᵥ v) / 2) * avg fun p => Real.cos (θ p.2 + probe j.val s t (row u U H Q B ξ c p))| ≤ τ := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 hb
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  set x := row u U H Q B ξ c with hx
  set N : ℕ := Fintype.card (Leaf m b) with hN
  have N0 : (0 : ℝ) < N := by rw [hN]; exact_mod_cast Fintype.card_pos
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have avg_le : ∀ (F : Leaf m b → ℝ) (C : ℝ), (∀ α, F α ≤ C) → (N : ℝ)⁻¹ * ∑ α, F α ≤ C := by
    intro F C hF
    rw [inv_mul_le_iff₀ N0]
    refine (Finset.sum_le_sum fun α _ => hF α).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hN]
  have S1 : ∀ j < m, sched R m (j + 1) - sched R m j = qc R m (j + 1) - qc R m j := by
    intro j hj
    rw [sched, sched, min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)]
  by_cases hj : j.val < m
  swap
  · have jm : j.val = m := le_antisymm (Nat.lt_succ_iff.1 j.2) (not_lt.1 hj)
    have e0 : sched R m (j.val + 1) - sched R m j.val = 0 := by
      rw [sched, sched, jm, min_self, min_eq_right (Nat.le_succ m), sub_self]
    have e1 : ∀ p : Leaf m b × Fin n, (x p).1 j = 0 := fun p => dif_neg hj
    simp only [e1, zero_dotProduct, add_zero]
    rw [e0, zero_mulVec, dotProduct_zero, neg_zero, zero_div, Real.exp_zero, one_mul, sub_self, abs_zero]
    exact hτ
  set jj : Fin m := ⟨j.val, hj⟩ with hjj
  set lam := Real.exp (-(v ⬝ᵥ (sched R m (j.val + 1) - sched R m j.val) *ᵥ v) / 2) with hlam
  have lam' : lam = Real.exp (-(v ⬝ᵥ (qc R m (jj.val + 1) - qc R m jj.val) *ᵥ v) / 2) := by
    rw [hlam, S1 _ hj]
  rw [avg_prod fun α i => Real.cos (θ i + (probe j.val s t (x (α, i)) + (x (α, i)).1 j ⬝ᵥ v)), avg_prod fun α i => Real.cos (θ i + probe j.val s t (x (α, i)))]
  simp only [avg, Fintype.card_fin]
  rw [← hN, mul_left_comm lam, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  set F : Leaf m b → ℝ := fun α =>
    (n : ℝ)⁻¹ * ∑ i, Real.cos (θ i + (probe j.val s t (x (α, i)) + (x (α, i)).1 j ⬝ᵥ v)) -
      lam * ((n : ℝ)⁻¹ * ∑ i, Real.cos (θ i + probe j.val s t (x (α, i)))) with hF
  change |(N : ℝ)⁻¹ * ∑ α, F α| ≤ τ
  -- resample the letter at depth `j`
  have same : ∀ (α : Leaf m b) (a : Fin b) (i : Fin n),
      probe j.val s t (x (Function.update α jj a, i)) = probe j.val s t (x (α, i)) := by
    intro α a i
    have ag : agree j.val (Function.update α jj a) α := by
      intro k hk
      exact Function.update_of_ne (fun h => by rw [h] at hk; exact lt_irrefl _ hk) _ _
    unfold probe
    refine congrArg₂ (fun y z : ℝ => y + z) (Finset.sum_congr rfl fun l _ => ?_)
      (Finset.sum_congr rfl fun l _ => ?_)
    · refine congrArg (fun z => s l ⬝ᵥ z) ?_
      unfold Access.cut
      split_ifs with hl
      · have hl' : l.val < m := lt_of_lt_of_le hl hj.le
        change (if h : l.val < m then inc B ⟨l.val, h⟩ (Function.update α jj a) (ξ i) else 0) =
          if h : l.val < m then inc B ⟨l.val, h⟩ α (ξ i) else 0
        rw [dif_pos hl', dif_pos hl']
        exact inc_congr B _ (fun k hk => ag k (lt_of_lt_of_le hk (Nat.succ_le_of_lt hl))) _
      · rfl
    · refine congrArg (fun z => t l ⬝ᵥ z) ?_
      unfold Access.cut
      split_ifs with hl
      · have h1 : agree l.val (Function.update α jj a) α := agree_mono (by omega) ag
        have h2 : agree (l.val - 1) (Function.update α jj a) α :=
          agree_mono (by omega) ag
        change c⁻¹ • (node u U H Q l.val (Function.update α jj a) i -
            node u U H Q (l.val - 1) (Function.update α jj a) i) =
          c⁻¹ • (node u U H Q l.val α i - node u U H Q (l.val - 1) α i)
        rw [node_congr u U H Q _ h1, node_congr u U H Q _ h2]
      · rfl
  have key : ∀ α, |(b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a)| ≤ τ := by
    intro α
    have b0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    set G : Fin n → ℂ := fun i => (b : ℂ)⁻¹ * ∑ a : Fin b,
      Complex.exp ((v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) * Complex.I) -
        (lam : ℂ) with hG
    set P : Fin n → ℝ := fun i => θ i + probe j.val s t (x (α, i)) with hP
    have e1 : (b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a) =
        (n : ℝ)⁻¹ * ∑ i, (Complex.exp ((P i : ℝ) * Complex.I) * G i).re := by
      have inner : ∀ i, (b : ℝ)⁻¹ * ∑ a : Fin b,
          (Real.cos (P i + v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i)) -
            lam * Real.cos (P i)) =
          (Complex.exp ((P i : ℝ) * Complex.I) * G i).re := by
        intro i
        have h1 : Complex.exp ((P i : ℝ) * Complex.I) * G i =
            (b : ℂ)⁻¹ * (∑ a : Fin b, Complex.exp (((P i +
              v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) : ℂ) * Complex.I)) -
            (lam : ℂ) * Complex.exp ((P i : ℝ) * Complex.I) := by
          have e : ∀ a : Fin b, Complex.exp (((P i +
              v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) : ℂ) * Complex.I) =
              Complex.exp ((P i : ℝ) * Complex.I) *
              Complex.exp ((v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i) : ℝ) * Complex.I) := by
            intro a
            rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
          simp only [e, ← Finset.mul_sum]
          rw [hG]
          ring
        have h2 : ((b : ℂ))⁻¹ = (((b : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [h1, h2, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.re_sum]
        simp only [Complex.exp_ofReal_mul_I_re]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_sub, ← mul_assoc (b : ℝ)⁻¹ (b : ℝ), inv_mul_cancel₀ b0, one_mul]
      have eF : ∀ a : Fin b, F (Function.update α jj a) = (n : ℝ)⁻¹ * ∑ i,
          (Real.cos (P i + v ⬝ᵥ inc B jj (Function.update α jj a) (ξ i)) -
            lam * Real.cos (P i)) := by
        intro a
        have e2 : ∀ i, (x (Function.update α jj a, i)).1 j =
            inc B jj (Function.update α jj a) (ξ i) := fun i => dif_pos hj
        simp only [hF, same, e2, hP]
        rw [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        rw [mul_left_comm lam]
        congr 2
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [dotProduct_comm, add_assoc]
      simp only [eF, ← inner, ← Finset.mul_sum]
      rw [mul_left_comm, Finset.sum_comm]
    rw [e1]
    refine le_trans ?_ (htest jj α v vv)
    rw [abs_mul, abs_of_nonneg (inv_nonneg.2 n0.le)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => ?_)) (inv_nonneg.2 n0.le)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hG, lam']
  have res : (N : ℝ)⁻¹ * ∑ α, F α =
      (N : ℝ)⁻¹ * ∑ α, (b : ℝ)⁻¹ * ∑ a, F (Function.update α jj a) := by
    rw [← Finset.mul_sum Finset.univ _ ((b : ℝ)⁻¹), sum_update jj F, ← mul_assoc (b : ℝ)⁻¹,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 hb.ne' : (b : ℝ) ≠ 0), one_mul]
  rw [res, abs_mul, abs_of_nonneg (inv_nonneg.2 N0.le)]
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (inv_nonneg.2 N0.le)) (avg_le _ _ key)

/-- The rows of a finite law on a tree. -/
theorem grown_of_cell {e K τ D₀ : ℝ} {T : ℕ → Matrix (Fin r) (Fin r) ℝ} {S : Set (Matrix (Fin n) (Fin r) ℝ)} {ν : Measure (Fin r → ℝ)}
    (hb : 0 < b) (hK : K ≤ 6 * r * (m + 1)) (h : Cell r m 0 e u K τ (law u U H Q B ξ c) ν T)
    (test : ∀ (j : Fin (m + 1)) (s t : Fin (m + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : Fin n → ℝ), v ⬝ᵥ v ≤ τ⁻¹ →
      |(avg fun p => Real.cos (θ p.2 + (probe j s t (row u U H Q B ξ c p) + (row u U H Q B ξ c p).1 j ⬝ᵥ v))) -
        Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2) * avg fun p => Real.cos (θ p.2 + probe j s t (row u U H Q B ξ c p))| ≤ τ)
    (near : ∃ Y : Leaf m b → Matrix (Fin n) (Fin r) ℝ, (∀ α, Y α ∈ S) ∧
      (avg fun p => (out u (row u U H Q B ξ c p) - Y p.1 p.2) ⬝ᵥ (out u (row u U H Q B ξ c p) - Y p.1 p.2)) ≤ D₀) :
    Grown u e τ D₀ T S (row u U H Q B ξ c) := by
  have mean {f : Rows r (m + 1) → ℝ} (hf : Measurable f) : (avg fun p => f (row u U H Q B ξ c p)) = ∫ y, f y ∂(law u U H Q B ξ c) :=
    (integral_law u U H Q B ξ c hf).symm
  have dm (a : Fin r → ℝ) : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
  refine ⟨hb, h.sched, ?_, test, fun a => ?_, fun i hi a => ?_, near⟩
  · rw [mean (f := fun y => ‖y‖ ^ 2) (continuous_norm.pow 2).measurable]
    exact h.bound.trans hK
  · rw [mean (f := fun y => (a ⬝ᵥ disp y) ^ 2) ((dm a).comp Access.measurable_disp)]
    have h1 := h.disp a
    rwa [zero_smul, sub_zero, one_mulVec] at h1
  · have m2 : Measurable fun y : Rows r (m + 1) => ∑ j : Fin (m + 1), if i < j.1 then y.2 j else 0 := by
      refine Finset.measurable_fun_sum _ fun j _ => ?_
      split_ifs
      · exact (measurable_pi_apply j).comp measurable_snd
      · exact measurable_const
    rw [mean (f := fun y => (a ⬝ᵥ ∑ j : Fin (m + 1), if i < j.1 then y.2 j else 0) ^ 2) ((dm a).comp m2)]
    exact h.late i hi a
end Multi
#print axioms Multi.tree_test
#print axioms Multi.grown_of_cell
