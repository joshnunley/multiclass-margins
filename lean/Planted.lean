import Raise
import Ledger
import Failure
/-! The rows of a stable rule on a tree, with the labels put in front. They satisfy the finite conditions on labelled rows
up to the slack of the last shifts, so their outputs stay away from the cones of the labels below the threshold. -/
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Rows Schedule probe Growing)
open Access.Grove (Leaf defect)
open Access.Exposure (gmat)
open Access.Steady (avg avg_prod avg_const avg_mono avg_add avg_mul_left avg_le avg_abs_le avg_nonneg)
variable {m b r n : ℕ} (Δ : Simplex r)

/-- The uniform law on a finite family. -/
def census {ι E : Type*} [Fintype ι] [MeasurableSpace E] (y : ι → E) : Measure E := (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ p, Measure.dirac (y p)

section Census
variable {ι E : Type*} [Fintype ι] [MeasurableSpace E] (y : ι → E)

theorem census_mean {f : E → ℝ} (hf : Measurable f) : ∫ x, f x ∂(census y) = avg fun p => f (y p) := by
  unfold census avg
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp only [integral_dirac' f _ hf.stronglyMeasurable, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  · intro p _
    exact integrable_dirac' hf.stronglyMeasurable enorm_lt_top

theorem census_prob [Nonempty ι] : IsProbabilityMeasure (census y) := by
  refine ⟨?_⟩
  rw [census, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

theorem census_int [Nonempty ι] {f : E → ℝ} (hf : Measurable f) : Integrable f (census y) := by
  unfold census
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  exact integrable_finsetSum_measure.2 fun p _ => integrable_dirac' hf.stronglyMeasurable enorm_lt_top
end Census

theorem avg_fin (f : Fin n → ℝ) : avg f = (n:ℝ)⁻¹ * ∑ i, f i := by rw [avg, Fintype.card_fin]

/-- The rows of a tree with their labels. -/
def tagged (ℓ : Fin n → Fin (r + 1)) (x : Leaf m b × Fin n → Rows r (m + 1)) (p : Leaf m b × Fin n) : Rows r (m + 1 + 1) := badge (ofLp (Δ.v (ℓ p.2))) (x p)

variable {u e τ D₀ : ℝ} {T : ℕ → Mt r} {S : Set (Matrix (Fin n) (Fin r) ℝ)} {x : Leaf m b × Fin n → Rows r (m + 1)}

/-- **Labelled rows on a tree satisfy the finite conditions.** -/
theorem grown_draft (h : Grown u e τ D₀ T S x) (hn : 0 < n) (he : 0 ≤ e) (hτ : 0 < τ) (ℓ : Fin n → Fin (r + 1))
    (hl : ∀ l, |share ℓ l - ((r:ℝ) + 1)⁻¹| ≤ τ) :
    Draft Δ e (6 * r * (m + 1) + 1) τ (m + 1) (fun j => T (j - 1)) (census (tagged Δ ℓ x)) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 h.branch
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  have T0 : T 0 = 0 := h.sched.zero
  refine ⟨census_prob _, ⟨T0, h.sched.one, fun j hj => ?_⟩, T0, fun f hf => census_int _ hf, ?_, ?_, ?_, ?_, fun l => ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · change (T 0 - T 0).PosSemidef
      rw [sub_self]; exact PosSemidef.zero
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      exact h.sched.mono i (by omega)
  · rw [census_mean _ (by fun_prop)]
    have h1 : (avg fun p => ‖tagged Δ ℓ x p‖ ^ 2) ≤ avg fun p => ‖x p‖ ^ 2 + 1 := avg_mono fun p => badge_norm (vertex_sup Δ _) _
    refine h1.trans ?_
    rw [avg_add, avg_const]
    linarith [h.bound]
  · intro j s a v θ hθ hs ha
    have m1 : Measurable fun x : Rows r (m + 1 + 1) => Real.cos (θ + (probe j s a x + x.1 j ⬝ᵥ v)) := by unfold dotProduct; fun_prop
    have m2 : Measurable fun x : Rows r (m + 1 + 1) => Real.cos (θ + probe j s a x) := by fun_prop
    rw [census_mean _ m1, census_mean _ m2]
    refine Fin.cases ?_ (fun i => ?_) j
    · have h2 (p : Leaf m b × Fin n) : (tagged Δ ℓ x p).1 0 = 0 := rfl
      have h3 : T ((0 : Fin (m + 1 + 1)) + 1 - 1) - T ((0 : Fin (m + 1 + 1)) - 1) = 0 := by
        change T 0 - T 0 = 0
        exact sub_self _
      simp only [h2, h3, zero_dotProduct, add_zero, zero_mulVec, dotProduct_zero, neg_zero, zero_div, Real.exp_zero, one_mul, sub_self, abs_zero]
      exact hτ.le
    · have h2 (p : Leaf m b × Fin n) : Real.cos (θ + (probe (i.succ : Fin (m + 1 + 1)) s a (tagged Δ ℓ x p) + (tagged Δ ℓ x p).1 i.succ ⬝ᵥ v)) =
          Real.cos ((θ + a 0 ⬝ᵥ ofLp (Δ.v (ℓ p.2))) + (probe i (fun i => s i.succ) (fun i => a i.succ) (x p) + (x p).1 i ⬝ᵥ v)) := by
        rw [Fin.val_succ, tagged, badge_probe]
        change Real.cos (θ + (_ + _ + (x p).1 i ⬝ᵥ v)) = _
        congr 1; ring
      have h3 (p : Leaf m b × Fin n) : Real.cos (θ + probe (i.succ : Fin (m + 1 + 1)) s a (tagged Δ ℓ x p)) =
          Real.cos ((θ + a 0 ⬝ᵥ ofLp (Δ.v (ℓ p.2))) + probe i (fun i => s i.succ) (fun i => a i.succ) (x p)) := by
        rw [Fin.val_succ, tagged, badge_probe]
        congr 1; ring
      have h4 : T ((i.succ : Fin (m + 1 + 1)) + 1 - 1) - T ((i.succ : Fin (m + 1 + 1)) - 1) = T (i + 1) - T i := by
        rw [Fin.val_succ]; rfl
      simp only [h2, h3, h4]
      exact h.test i (fun i => s i.succ) (fun i => a i.succ) v (fun q => θ + a 0 ⬝ᵥ ofLp (Δ.v (ℓ q)))
        ((le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => Access.dot_nonneg' _)).trans hs)
  · intro i hi a
    have m1 : Measurable fun x : Rows r (m + 1 + 1) => (a ⬝ᵥ ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 := by
      have h : Measurable fun x : Rows r (m + 1 + 1) => ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0 := by
        refine Finset.measurable_sum _ fun j _ => ?_
        split_ifs <;> fun_prop
      have h2 : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
      exact h2.comp h
    have a0 : 0 ≤ e * (a ⬝ᵥ a) := mul_nonneg he (Access.dot_nonneg' a)
    rw [census_mean _ m1]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [tagged, badge_all]
      refine (h.disp a).trans ?_
      change a ⬝ᵥ a ≤ a ⬝ᵥ (1 - T 0) *ᵥ a + e * (a ⬝ᵥ a)
      rw [T0, sub_zero, one_mulVec]
      linarith
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
      simp only [tagged, Nat.succ_eq_add_one, badge_tail]
      rcases (Nat.lt_succ_iff.1 (by omega : i < m + 1)).lt_or_eq with h1 | rfl
      · exact h.late i h1 a
      · have h2 (p : Leaf i b × Fin n) : (∑ j : Fin (i + 1), if i < j.1 then (x p).2 j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => if_neg (by omega)
        simp only [h2, dotProduct_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, avg_const]
        change 0 ≤ a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
        rw [h.sched.one, sub_self, zero_mulVec, dotProduct_zero, zero_add]
        exact a0
  · rw [census_mean _ (stray_cont Δ).measurable]
    have h2 (p : Leaf m b × Fin n) : stray Δ (tagged Δ ℓ x p) = 0 := (stray_zero Δ).2 ⟨ℓ p.2, rfl⟩
    simp only [h2, avg_const]
  · have m1 : Continuous fun x : Rows r (m + 1 + 1) => bump Δ l (x.2 0) := (bump_cont Δ l).comp ((continuous_apply 0).comp continuous_snd)
    rw [census_mean _ m1.measurable]
    have h2 (p : Leaf m b × Fin n) : bump Δ l ((tagged Δ ℓ x p).2 0) = if ℓ p.2 = l then 1 else 0 := bump_v Δ l (ℓ p.2)
    simp only [h2]
    rw [avg_prod fun (_ : Leaf m b) i => if ℓ i = l then (1:ℝ) else 0, avg_const]
    have h3 := hl l
    rwa [share, ← avg_fin] at h3

/-- Their outputs are close to the cones on average if the tables of the leaves are. -/
theorem grown_haze {t A : ℝ} (ℓ : Fin n → Fin (r + 1)) (hn : 0 < n) (h : Grown u e τ D₀ T {Y | meanGap Δ t ℓ Y ≤ A} x) :
    ∫ y, haze Δ t u y ∂(census (tagged Δ ℓ x)) ≤ √(2 * A + 2 * D₀) := by
  have : Nonempty (Fin b) := Fin.pos_iff_nonempty.1 h.branch
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
  obtain ⟨Y, hY, hD⟩ := h.near
  rw [census_mean _ (haze_cont Δ t u).measurable]
  refine (avg_mono fun p => le_abs_self _).trans (avg_abs_le ?_)
  have h1 (p : Leaf m b × Fin n) : haze Δ t u (tagged Δ ℓ x p) ^ 2 ≤ 2 * ‖Δ.push t (ℓ p.2) (toLp 2 (Y p.1 p.2))‖ ^ 2 +
      2 * ((Access.out u (x p) - Y p.1 p.2) ⬝ᵥ (Access.out u (x p) - Y p.1 p.2)) := by
    rw [haze_v Δ (j := ℓ p.2) rfl, tagged, badge_exit]
    set o := Access.out u (x p)
    have h3 := Δ.push_lip (t := t) (l := ℓ p.2) (toLp 2 o) (toLp 2 (Y p.1 p.2))
    have h4 : ‖(toLp 2 o : Ev r) - toLp 2 (Y p.1 p.2)‖ ^ 2 = (o - Y p.1 p.2) ⬝ᵥ (o - Y p.1 p.2) := by
      rw [← toLp_sub, EuclideanSpace.norm_sq_eq, dotProduct]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, _root_.sq]
    rw [← h4]
    have h5 : ‖Δ.push t (ℓ p.2) (toLp 2 o)‖ ≤ ‖Δ.push t (ℓ p.2) (toLp 2 (Y p.1 p.2))‖ + ‖(toLp 2 o : Ev r) - toLp 2 (Y p.1 p.2)‖ := by
      have := norm_sub_norm_le (Δ.push t (ℓ p.2) (toLp 2 o)) (Δ.push t (ℓ p.2) (toLp 2 (Y p.1 p.2)))
      linarith
    refine (pow_le_pow_left₀ (le_min zero_le_one (norm_nonneg _)) ((min_le_right _ _).trans h5) 2).trans ?_
    nlinarith [sq_nonneg (‖Δ.push t (ℓ p.2) (toLp 2 (Y p.1 p.2))‖ - ‖(toLp 2 o : Ev r) - toLp 2 (Y p.1 p.2)‖)]
  refine (avg_mono h1).trans ?_
  rw [avg_add, avg_mul_left, avg_mul_left, avg_prod fun (α : Leaf m b) i => ‖Δ.push t (ℓ i) (toLp 2 (Y α i))‖ ^ 2]
  have h2 : (avg fun α => avg fun i => ‖Δ.push t (ℓ i) (toLp 2 (Y α i))‖ ^ 2) ≤ A := avg_le fun α => by
    have h3 : meanGap Δ t ℓ (Y α) ≤ A := hY α
    rwa [meanGap, ← avg_fin] at h3
  linarith

theorem gap_closed (t A : ℝ) (ℓ : Fin n → Fin (r + 1)) : IsClosed {Y : Matrix (Fin n) (Fin r) ℝ | meanGap Δ t ℓ Y ≤ A} := by
  refine isClosed_le ?_ continuous_const
  unfold meanGap
  refine continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)
  exact ((Δ.push_cont (t := t) (l := ℓ i)).comp ((PiLp.continuous_toLp 2 _).comp (continuous_apply i))).norm.pow 2

/-- **Stable rules below the threshold.** There is one level such that no rule that changes little under noise is below it with a
fixed probability in infinitely many dimensions, for labels in nearly equal shares. -/
theorem planted (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 < u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ δ : ℝ, 0 < δ → ∃ η > 0, ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ τ > 0, ∀ n d : ℕ → ℕ, Growing n d u →
      ∀ (Q : ∀ k, Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ) (ℓ : ∀ k, Fin (n k) → Fin (r + 1)),
      ¬ ∃ᶠ k in atTop, (∀ l, |share (ℓ k) l - ((r:ℝ) + 1)⁻¹| ≤ τ) ∧ (Measurable (Q k) ∧ (∀ X, (Q k X)ᵀ * Q k X = 1) ∧ defect (Q k) ρ ≤ ENNReal.ofReal η) ∧
        ENNReal.ofReal δ ≤ gmat (Fin (n k)) (Fin (d k)) {X | meanGap Δ t (ℓ k) (X * Q k X) ≤ ε} := by
  obtain ⟨e, he, ε, hε, floor⟩ := loose_floor Δ hr Z hu hd
  refine ⟨ε ^ 2 / 4, by positivity, fun δ hδ => ?_⟩
  obtain ⟨η, hη, h⟩ := tree_rows r hu he hδ
  refine ⟨η, hη, fun ρ h0 h1 => ?_⟩
  obtain ⟨m, hm, h⟩ := h ρ h0 h1
  obtain ⟨τ₀, hτ₀, hno⟩ := no_draft Δ (floor (m + 1)) (6 * r * (m + 1) + 1)
  have hτ : 0 < min τ₀ 1 := lt_min hτ₀ one_pos
  refine ⟨min τ₀ 1, hτ, fun n d hg Q ℓ hf => ?_⟩
  obtain ⟨k, hk, hn, b, T, x, hx⟩ := h (min τ₀ 1) (min (ε ^ 2 / 4) 1) hτ (min_le_right _ _) (by positivity) (min_le_right _ _) n d hg Q
    (fun k => {Y | meanGap Δ t (ℓ k) Y ≤ ε ^ 2 / 4}) (fun k => gap_closed Δ t _ (ℓ k)) (fun k => ∀ l, |share (ℓ k) l - ((r:ℝ) + 1)⁻¹| ≤ min τ₀ 1) hf
  have h2 := hno _ hτ (min_le_left _ _) _ _ (grown_draft Δ hx hn he.le hτ (ℓ k) hk)
  have h3 := h2.trans_le (grown_haze Δ (ℓ k) hn hx)
  refine absurd h3 (not_lt.2 ((Real.sqrt_le_sqrt (?_ : _ ≤ ε ^ 2)).trans_eq (Real.sqrt_sq hε.le)))
  linarith [min_le_left (ε ^ 2 / 4) 1]
end Multi
#print axioms Multi.planted
