import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
/-! Finite nets of bounded sets in a finite-dimensional space, by comparison
of volumes. -/
open MeasureTheory Set Metric Module
open scoped ENNReal
noncomputable section
namespace Projection.Law
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Separated points of a ball are few. -/
theorem separated_card {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) (N : Finset E)
    (hN : ∀ x ∈ N, ‖x‖ ≤ R) (hs : ∀ x ∈ N, ∀ y ∈ N, x ≠ y → η < dist x y) :
    (N.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hdis : (N : Set E).PairwiseDisjoint fun x => ball x (η / 2) := by
    intro x hx y hy hxy
    refine ball_disjoint_ball ?_
    have := hs x hx y hy hxy
    linarith
  have hsub : ⋃ x ∈ N, ball x (η / 2) ⊆ closedBall 0 (R + η / 2) := by
    refine iUnion₂_subset fun x hx y hy => ?_
    rw [mem_closedBall_zero_iff]
    have h1 := mem_ball.mp hy
    rw [dist_eq_norm] at h1
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ _ := by linarith [hN x hx]
  have hv := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdis fun _ _ => measurableSet_ball] at hv
  simp_rw [Measure.addHaar_ball_of_pos μ _ (half_pos hη)] at hv
  rw [Measure.addHaar_closedBall μ _ (by linarith), Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hv
  have hb : μ (ball 0 1) ≠ 0 := (measure_ball_pos μ 0 one_pos).ne'
  have hb' : μ (ball 0 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h1 := (ENNReal.mul_le_mul_iff_left hb hb').mp hv
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
  have e : (1 + 2 * R / η) = (R + η / 2) / (η / 2) := by field_simp; ring
  rw [e, div_pow, le_div_iff₀ (by positivity)]
  exact h1

/-- A bounded set has a net of points of the set with at most `(1 + 2 R / η) ^ dim` points. -/
theorem exists_net {R η : ℝ} (hR : 0 ≤ R) (hη : 0 < η) {S : Set E} (hS : ∀ x ∈ S, ‖x‖ ≤ R) :
    ∃ N : Finset E, (∀ x ∈ N, x ∈ S) ∧ (∀ x ∈ S, ∃ y ∈ N, dist x y ≤ η) ∧
      (N.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E := by
  classical
  let P (N : Finset E) : Prop := (∀ x ∈ N, x ∈ S) ∧ ∀ x ∈ N, ∀ y ∈ N, x ≠ y → η < dist x y
  have hP {N : Finset E} (h : P N) : (N.card : ℝ) ≤ (1 + 2 * R / η) ^ finrank ℝ E :=
    separated_card hR hη N (fun x hx => hS x (h.1 x hx)) h.2
  let A : Set ℕ := {m | ∃ N, P N ∧ N.card = m}
  have hA : A.Nonempty := ⟨0, ∅, by simp [P], rfl⟩
  have hB : BddAbove A := by
    refine ⟨⌈(1 + 2 * R / η) ^ finrank ℝ E⌉₊, ?_⟩
    rintro m ⟨N, hN, rfl⟩
    exact_mod_cast (hP hN).trans (Nat.le_ceil _)
  obtain ⟨N, hN, hc⟩ := Nat.sSup_mem hA hB
  refine ⟨N, hN.1, fun x hx => ?_, hP hN⟩
  by_contra hcon
  push Not at hcon
  have hxN : x ∉ N := fun h => by have := hcon x h; rw [dist_self] at this; linarith
  have hins : P (insert x N) := by
    refine ⟨fun y hy => ?_, fun y hy z hz hyz => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | h
      · exact hx
      · exact hN.1 y h
    · rcases Finset.mem_insert.mp hy with rfl | h
      · rcases Finset.mem_insert.mp hz with rfl | h'
        · exact absurd rfl hyz
        · exact hcon z h'
      · rcases Finset.mem_insert.mp hz with rfl | h'
        · rw [dist_comm]; exact hcon y h
        · exact hN.2 y h z h' hyz
  have := le_csSup hB ⟨insert x N, hins, rfl⟩
  rw [Finset.card_insert_of_notMem hxN, hc] at this
  omega

end Projection.Law
#print axioms Projection.Law.exists_net
