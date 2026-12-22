import Bands.PriceOrder

/-! A price list read along an arbitrary schedule of times. On each step of the schedule the
recursion is bounded by one shift, made at a price known before the step. -/

noncomputable section
open MeasureTheory Set Filter Finset
namespace Band

variable {f : ℝ → ℝ} {p : ℝ} {L : List (ℝ × ℝ)}

/-- Profiles `V j` and prices `P j` at the times `τ j` of a schedule. -/
structure Track (J : ℕ) (τ : ℕ → ℝ) (V : ℕ → ℝ → ℝ) (P : ℕ → ℝ) : Prop where
  prof : ∀ j ≤ J, Profile (V j)
  pos : ∀ j ≤ J, 0 < P j
  mono : ∀ j < J, P j ≤ P (j + 1)
  step : ∀ j < J, ∀ x q, V j x ≤ heat (τ (j + 1) - τ j) (V (j + 1))
    (x + (1 / P j - 1 / P (j + 1)) * q) + (1 / P j - 1 / P (j + 1)) * q ^ 2

/-- One step of the schedule, with all stages that fall into it. -/
lemma evolve_shift (hL : Steps p L) (hp : 0 < p) (hf : Profile f) (x q : ℝ) :
    evolve L p f x ≤ heat (span L) f (x + (1 / last p L - 1 / p) * q) +
      (1 / last p L - 1 / p) * q ^ 2 := by
  refine (evolve_const hL hp le_rfl hf hf (fun x => by simp) x).trans ?_
  exact drop_le (drop_size (hL.last_pos hp) hL.last_le) (heat_nonneg hf.nonneg) x q

/-- Every price list can be read along every schedule of the same length. -/
theorem track (J : ℕ) (τ : ℕ → ℝ) (hτ : ∀ j < J, τ j ≤ τ (j + 1)) (hL : Steps p L) (hp : 0 < p)
    (hf : Profile f) (hs : span L = τ J - τ 0) :
    ∃ V P, Track J τ V P ∧ V J = f ∧ P J = p ∧ V 0 = evolve L p f ∧
      ∑ j ∈ range J, P j * (τ (j + 1) - τ j) ≤ budget L := by
  induction J generalizing L p f with
  | zero =>
    have hn : L = [] := by
      by_contra h
      have := hL.span_pos h
      rw [hs, sub_self] at this
      exact lt_irrefl _ this
    subst hn
    exact ⟨fun _ => f, fun _ => p, ⟨fun _ _ => hf, fun _ _ => hp, fun j hj => absurd hj (by omega),
      fun j hj => absurd hj (by omega)⟩, rfl, rfl, rfl, by simp⟩
  | succ J ih =>
    have h0 : 0 ≤ τ (J + 1) - τ J := sub_nonneg.2 (hτ J (Nat.lt_succ_self J))
    have hmon : ∀ j ≤ J, τ 0 ≤ τ j := by
      intro j hj
      induction j with
      | zero => exact le_rfl
      | succ j ihj => exact (ihj (by omega)).trans (hτ j (by omega))
    obtain ⟨M, N, m1, m2, m3, m4, m5⟩ : ∃ M N, span M = τ (J + 1) - τ J ∧ Steps p (M ++ N) ∧
        span N = τ J - τ 0 ∧ budget (M ++ N) = budget L ∧
        evolve (M ++ N) p f = evolve L p f := by
      rcases h0.eq_or_lt with h1 | h1
      · exact ⟨[], L, by simpa using h1, hL, by rw [hs]; linarith, rfl, rfl⟩
      rcases (hmon J le_rfl).eq_or_lt with h2 | h2
      · exact ⟨L, [], by rw [hs, h2], by simpa using hL, by simp [h2], by simp, by simp⟩
      · obtain ⟨M, N, -, -, a3, a4, a5, a6, a7⟩ := cut hL h1 (by rw [hs]; linarith)
        exact ⟨M, N, a3, a4, by rw [a5, hs]; ring, a6, a7 f hf⟩
    obtain ⟨hM, hN⟩ := steps_append.1 m2
    have hq := hM.last_pos hp
    obtain ⟨V, P, hT, v1, v2, v3, v4⟩ := ih (fun j hj => hτ j (by omega)) hN hq
      (evolve_profile hM hf) m3
    have e1 : ∀ j ≤ J, Function.update V (J + 1) f j = V j := fun j hj =>
      Function.update_of_ne (by omega) _ _
    have e2 : ∀ j ≤ J, Function.update P (J + 1) p j = P j := fun j hj =>
      Function.update_of_ne (by omega) _ _
    refine ⟨Function.update V (J + 1) f, Function.update P (J + 1) p, ⟨?_, ?_, ?_, ?_⟩,
      Function.update_self .., Function.update_self .., ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge J j with h | h
      · obtain rfl : j = J + 1 := by omega
        rwa [Function.update_self]
      · rw [e1 j h]; exact hT.prof j h
    · intro j hj
      rcases Nat.lt_or_ge J j with h | h
      · obtain rfl : j = J + 1 := by omega
        rwa [Function.update_self]
      · rw [e2 j h]; exact hT.pos j h
    · intro j hj
      rw [e2 j (by omega)]
      rcases Nat.lt_or_ge j J with h | h
      · rw [e2 (j + 1) (by omega)]; exact hT.mono j h
      · obtain rfl : j = J := by omega
        rw [Function.update_self, v2]; exact hM.last_le
    · intro j hj x q
      rw [e2 j (by omega), e1 j (by omega)]
      rcases Nat.lt_or_ge j J with h | h
      · rw [e2 (j + 1) (by omega), e1 (j + 1) (by omega)]; exact hT.step j h x q
      · obtain rfl : j = J := by omega
        rw [Function.update_self, Function.update_self, v1, v2, ← m1]
        exact evolve_shift hM hp hf x q
    · rw [e1 0 (by omega), v3, ← evolve_append, m5]
    · rw [sum_range_succ, e2 J le_rfl, v2, ← m4, budget_append, ← m1]
      have h3 : ∑ j ∈ range J, Function.update P (J + 1) p j * (τ (j + 1) - τ j) =
          ∑ j ∈ range J, P j * (τ (j + 1) - τ j) :=
        sum_congr rfl fun j hj => by rw [e2 j (mem_range.1 hj).le]
      rw [h3]
      linarith [hM.budget_ge]

/-- The same for the answer of a price. -/
theorem answer_track (J : ℕ) (τ : ℕ → ℝ) (hτ : ∀ j < J, τ j ≤ τ (j + 1)) {T : ℝ}
    (hL : IsPrice T L) (hs : T = τ J - τ 0) :
    ∃ V P, Track J τ V P ∧ (∃ q, 0 < q ∧ V J = base q 1 ∧ P J = q ∧
      ∀ s ∈ L.head?, s.2 = q) ∧ V 0 = answer L ∧
      ∑ j ∈ range J, P j * (τ (j + 1) - τ j) ≤ budget L := by
  obtain ⟨t, q, M, rfl, ht, hq, hM, h1, h2⟩ := hL.cases
  have hS : Steps q ((t, q) :: M) := ⟨ht, hq, le_rfl, hM⟩
  obtain ⟨V, P, a1, a2, a3, a4, a5⟩ := track J τ hτ hS hq (base_profile hq.le zero_le_one)
    (hL.span_eq.trans hs)
  exact ⟨V, P, a1, ⟨q, hq, a2, a3, by simp⟩, by rw [a4, answer_eq hq le_rfl], a5⟩

/-! ### Summation by parts -/

/-- Squares of the accumulated shifts, in terms of the innovations. -/
lemma shift_cost {P e q : ℕ → ℝ} {k : ℝ} (n : ℕ) (hP : ∀ j ≤ n, 0 < P j)
    (h0 : q 0 = k * P 0 ^ 2 * e 0)
    (h1 : ∀ j < n, q (j + 1) = q j + k * P (j + 1) ^ 2 * (e (j + 1) - e j)) :
    ∑ j ∈ range n, (1 / P j - 1 / P (j + 1)) * q j + q n / P n =
      k * (P 0 * e 0 + ∑ j ∈ range n, P (j + 1) * (e (j + 1) - e j)) := by
  induction n with
  | zero =>
    have := hP 0 le_rfl
    simp only [range_zero, sum_empty, zero_add, add_zero, h0]
    field_simp
  | succ n ih =>
    have a := ih (fun j hj => hP j (by omega)) fun j hj => h1 j (by omega)
    have b1 := hP n (by omega)
    have b2 := hP (n + 1) le_rfl
    rw [sum_range_succ, sum_range_succ, h1 n (Nat.lt_succ_self n)]
    have c : ∑ j ∈ range n, (1 / P j - 1 / P (j + 1)) * q j =
        k * (P 0 * e 0 + ∑ j ∈ range n, P (j + 1) * (e (j + 1) - e j)) - q n / P n := by linarith
    rw [c]
    field_simp
    ring

/-- The price of the innovations is at most the integral of the price. -/
lemma shift_budget {P e s : ℕ → ℝ} (J : ℕ) (hP : ∀ j < J, P j ≤ P (j + 1)) (h0 : 0 ≤ P 0)
    (s0 : s 0 = 0) (s1 : s J = 1) (he : e J ≤ 1) (hd : ∀ j < J, e J - e j ≤ 1 - s (j + 1)) :
    P 0 * e 0 + ∑ j ∈ range J, P (j + 1) * (e (j + 1) - e j) ≤
      ∑ j ∈ range J, P j * (s (j + 1) - s j) := by
  have h1 : ∀ n, P 0 * e 0 + ∑ j ∈ range n, P (j + 1) * (e (j + 1) - e j) =
      P n * e n + ∑ j ∈ range n, (P j - P (j + 1)) * e j := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, ← add_assoc, ih]; ring
  have h2 : ∀ n, ∑ j ∈ range n, (P j - P (j + 1)) * (e J - 1 + s (j + 1)) =
      (e J - 1) * (P 0 - P n) + ∑ j ∈ range n, P j * (s (j + 1) - s j) + P 0 * s 0 -
        P n * s n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  have h3 : ∑ j ∈ range J, (P j - P (j + 1)) * e j ≤
      ∑ j ∈ range J, (P j - P (j + 1)) * (e J - 1 + s (j + 1)) := by
    refine sum_le_sum fun j hj => ?_
    have hj := mem_range.1 hj
    exact mul_le_mul_of_nonpos_left (by linarith [hd j hj]) (by linarith [hP j hj])
  rw [h1 J]
  rw [h2 J, s0, s1] at h3
  nlinarith [mul_nonneg h0 (sub_nonneg.2 he)]

end Band
