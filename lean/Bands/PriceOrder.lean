import Bands.PriceList

/-! A larger price gives a larger answer, also when the two prices change at different times. A price
can be cut at any time, and space and time can be rescaled. -/

noncomputable section
open MeasureTheory Set Filter
namespace Band

variable {f g : ℝ → ℝ} {p q : ℝ} {L G : List (ℝ × ℝ)}

/-- Compare with a constant price `g` which stays above. The difference of reciprocals is kept as
a drop still to come. -/
lemma evolve_const (hL : Steps p L) (hp : 0 < p) (hpq : p ≤ q) (hf : Profile f) (hg : Profile g)
    (h : ∀ x, f x ≤ drop (1 / p - 1 / q) g x) (x : ℝ) :
    evolve L p f x ≤ drop (1 / last p L - 1 / q) (heat (span L) g) x := by
  induction L generalizing p f g with
  | nil => simpa [evolve, last] using h x
  | cons s L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hL
    have d1 := drop_size h2 h3
    have d2 := drop_size hp hpq
    have d3 := drop_size h2 (h3.trans hpq)
    have e : 1 / p - 1 / q + (1 / s.2 - 1 / p) = 1 / s.2 - 1 / q := by ring
    have h5 : ∀ x, drop (1 / s.2 - 1 / p) f x ≤ drop (1 / s.2 - 1 / q) g x := fun x => by
      rw [← e, ← drop_drop d2 d1 hg.nonneg]
      exact drop_mono d1 hf.nonneg h x
    have h6 : ∀ x, heat s.1 (drop (1 / s.2 - 1 / p) f) x ≤
        drop (1 / s.2 - 1 / q) (heat s.1 g) x := fun x =>
      (heat_mono (hf.drop d1) (hg.drop d3) h5 x).trans (heat_drop_le hg d3 x)
    have h7 := ih h4 h2 (h3.trans hpq) ((hf.drop d1).heat h1.le) (hg.heat h1.le) h6
    rwa [heat_heat hg h4.span_nonneg h1.le, add_comm, ← span_cons] at h7

/-- The first price is below the second at all times. The second list has the coarser stages. -/
inductive Below : List (ℝ × ℝ) → List (ℝ × ℝ) → Prop
  | nil : Below [] []
  | cons {L M G : List (ℝ × ℝ)} {t q : ℝ} (hL : L ≠ []) (hq : ∀ s ∈ L, s.2 ≤ q) (ht : span L = t)
      (h : Below M G) : Below (L ++ M) ((t, q) :: G)

lemma Below.eq_nil (h : Below L []) : L = [] := by
  generalize hG : ([] : List (ℝ × ℝ)) = G at h
  cases h with
  | nil => rfl
  | cons => simp at hG

/-- Monotonicity in the price. -/
theorem evolve_below (h : Below L G) (hL : Steps p L) (hG : Steps q G) (hp : 0 < p) (hpq : p ≤ q)
    (hf : Profile f) (hg : Profile g) (hfg : ∀ x, f x ≤ drop (1 / p - 1 / q) g x) (x : ℝ) :
    evolve L p f x ≤ evolve G q g x := by
  induction h generalizing p q f g with
  | nil => exact (hfg x).trans (drop_le_self (drop_size hp hpq) hg.nonneg x)
  | @cons L M G t r hne hr ht hb ih =>
    obtain ⟨g1, g2, g3, g4⟩ := hG
    rw [steps_append] at hL
    obtain ⟨hL, hM⟩ := hL
    rw [evolve_append]
    match L, hne with
    | (a, b) :: L, _ =>
      have hbr : b ≤ r := hr (a, b) (by simp)
      obtain ⟨l1, l2, l3, l4⟩ := hL
      have d1 := drop_size l2 l3
      have d2 := drop_size hp hpq
      have d3 := drop_size g2 g3
      have d4 := drop_size l2 hbr
      have e : 1 / p - 1 / q + (1 / b - 1 / p) = 1 / r - 1 / q + (1 / b - 1 / r) := by ring
      -- the drop that the larger price has not made yet
      have h5 : ∀ x, drop (1 / b - 1 / p) f x ≤
          drop (1 / b - 1 / r) (drop (1 / r - 1 / q) g) x := fun x => by
        rw [drop_drop d3 d4 hg.nonneg, ← e, ← drop_drop d2 d1 hg.nonneg]
        exact drop_mono d1 hf.nonneg hfg x
      have hg' := hg.drop d3
      have h6 : ∀ x, heat a (drop (1 / b - 1 / p) f) x ≤
          drop (1 / b - 1 / r) (heat a (drop (1 / r - 1 / q) g)) x := fun x =>
        (heat_mono (hf.drop d1) (hg'.drop d4) h5 x).trans (heat_drop_le hg' d4 x)
      have h7 := evolve_const l4 l2 hbr ((hf.drop d1).heat l1.le) (hg'.heat l1.le) h6
      rw [heat_heat hg' l4.span_nonneg l1.le, add_comm, ← span_cons (a, b), ht] at h7
      exact ih hM g4 (l4.last_pos l2) (l4.last_le.trans hbr)
        (evolve_profile (L := (a, b) :: L) ⟨l1, l2, l3, l4⟩ hf) (hg'.heat g1.le) h7

/-- A price may be started from any larger value. -/
lemma answer_eq {t : ℝ} (hq : 0 < q) (hqp : q ≤ p) (L : List (ℝ × ℝ)) :
    answer ((t, q) :: L) = evolve ((t, q) :: L) p (base p 1) := by
  rw [answer, evolve, drop_base hq hqp]

/-- A price which is larger at all times has the larger answer. -/
theorem answer_below (h : Below L G) {S : ℝ} (hL : IsPrice S L) (hG : Steps q G)
    (x : ℝ) : answer L x ≤ answer G x := by
  obtain ⟨t, p, M, rfl, ht, hp, hM, -, -⟩ := hL.cases
  cases G with
  | nil =>
    exact absurd h.eq_nil (by simp)
  | cons s G =>
    have hs := hG.2.1
    set P := max p s.2 with hP
    have h1 : answer ((t, p) :: M) = _ := answer_eq hp (le_max_left p s.2) M
    have h2 : answer ((s.1, s.2) :: G) = _ := answer_eq hs (le_max_right p s.2) G
    have hPp : 0 < P := hp.trans_le (le_max_left _ _)
    have hb := base_profile hPp.le zero_le_one
    rw [h1, show s :: G = (s.1, s.2) :: G from rfl, h2]
    refine evolve_below h ⟨ht, hp, le_max_left _ _, hM⟩ ⟨hG.1, hs, le_max_right _ _, hG.2.2.2⟩
      hPp le_rfl hb hb (fun x => ?_) x
    simp

lemma answer_profile {T : ℝ} (h : IsPrice T L) : Profile (answer L) := by
  obtain ⟨t, p, M, rfl, ht, hp, hM, -, -⟩ := h.cases
  exact evolve_profile hM ((base_profile hp.le zero_le_one).heat ht.le)

lemma evolve_cons (s : ℝ × ℝ) (L : List (ℝ × ℝ)) (p : ℝ) (f : ℝ → ℝ) :
    evolve (s :: L) p f = evolve L s.2 (heat s.1 (drop (1 / s.2 - 1 / p) f)) := rfl

lemma steps_cons (s : ℝ × ℝ) (L : List (ℝ × ℝ)) (p : ℝ) :
    Steps p (s :: L) ↔ 0 < s.1 ∧ 0 < s.2 ∧ s.2 ≤ p ∧ Steps s.2 L := Iff.rfl

/-- Splitting one stage in two does not change the evolution. -/
lemma evolve_split {a b q : ℝ} (hq : 0 < q) (hqp : q ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : Profile f) (L : List (ℝ × ℝ)) :
    evolve ((a, q) :: (b, q) :: L) p f = evolve ((a + b, q) :: L) p f := by
  rw [evolve_cons, evolve_cons, evolve_cons]
  simp only [sub_self, drop_zero]
  rw [heat_heat (hf.drop (drop_size hq hqp)) hb ha, add_comm]

/-- Cut a list of stages at an inner time. The evolution does not change. -/
lemma cut {h : ℝ} (hL : Steps p L) (h0 : 0 < h) (h1 : h < span L) :
    ∃ M N, M ≠ [] ∧ N ≠ [] ∧ span M = h ∧ Steps p (M ++ N) ∧ span N = span L - h ∧
      budget (M ++ N) = budget L ∧ (∀ f, Profile f → evolve (M ++ N) p f = evolve L p f) := by
  induction L generalizing p h with
  | nil => simp at h1; linarith
  | cons s L ih =>
    rw [steps_cons] at hL
    obtain ⟨l1, l2, l3, l4⟩ := hL
    rw [span_cons] at h1
    rcases lt_trichotomy h s.1 with hs | hs | hs
    · refine ⟨[(h, s.2)], (s.1 - h, s.2) :: L, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · rw [List.singleton_append, steps_cons, steps_cons]
        exact ⟨h0, l2, l3, sub_pos.2 hs, l2, le_rfl, l4⟩
      · rw [span_cons, span_cons]; ring
      · rw [List.singleton_append, budget_cons, budget_cons, budget_cons]; ring
      · intro f hf
        rw [List.singleton_append, evolve_split l2 l3 h0.le (sub_pos.2 hs).le hf]
        congr 2
        ext <;> simp
    · subst hs
      have hL' : L ≠ [] := by rintro rfl; simp at h1
      refine ⟨[s], L, by simp, hL', by simp, ?_, by rw [span_cons]; ring, ?_, fun f _ => ?_⟩
      all_goals rw [List.singleton_append]
      rw [steps_cons]
      exact ⟨l1, l2, l3, l4⟩
    · obtain ⟨M, N, a1, a2, a3, a4, a5, a6, a7⟩ := ih l4 (sub_pos.2 hs) (by linarith)
      refine ⟨s :: M, N, by simp, a2, by rw [span_cons, a3]; ring, ?_,
        by rw [a5, span_cons]; ring, ?_, fun f hf => ?_⟩
      · rw [List.cons_append, steps_cons]
        exact ⟨l1, l2, l3, a4⟩
      · rw [List.cons_append, budget_cons, a6, budget_cons]
      · rw [List.cons_append, evolve_cons, evolve_cons]
        exact a7 _ ((hf.drop (drop_size l2 l3)).heat l1.le)

/-- Rescale space by `r` and time by `r ^ 2`. -/
lemma heat_scale {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    heat (r ^ 2 * t) (fun x => f (x / r)) = fun x => heat t f (x / r) := by
  funext x
  have h1 : gauss (r ^ 2 * t) = (gauss t).map (fun y => r * y) := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    refine congrArg (ProbabilityTheory.gaussianReal 0) (NNReal.eq ?_)
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ ht]
    rfl
  rw [heat, h1, (measurableEmbedding_mulLeft₀ hr.ne').integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  congr 1
  field_simp

lemma drop_scale {r d : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    drop (r ^ 2 * d) (fun x => f (x / r)) = fun x => drop d f (x / r) := by
  funext x
  refine (Equiv.mulLeft₀ r hr.ne').iInf_congr fun z => ?_
  simp only [Equiv.mulLeft₀_apply]
  congr 1
  · congr 1; field_simp
  · ring

lemma evolve_scale {r : ℝ} (hr : 0 < r) (hL : Steps p L) (f : ℝ → ℝ) :
    evolve (L.map fun s => (r ^ 2 * s.1, s.2 / r ^ 2)) (p / r ^ 2) (fun x => f (x / r)) =
      fun x => evolve L p f (x / r) := by
  induction L generalizing p f with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, evolve]
    have e : 1 / (s.2 / r ^ 2) - 1 / (p / r ^ 2) = r ^ 2 * (1 / s.2 - 1 / p) := by
      rw [one_div_div, one_div_div]; ring
    rw [e, drop_scale hr, heat_scale hr hL.1.le, ih hL.2.2.2]

end Band
