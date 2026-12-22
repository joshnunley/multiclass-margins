import Roster
/-! A good transcript whose first requests read the labels gives a law of rows with labels that
satisfies all the finite conditions, if the output has a small loss. So above the squared ratio the
loss cannot be small. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Rows gauss Schedule probe unif gains shifts cells coef)
open Access.Exposure
variable {n d r J N : ℕ}

/-- Put a label in front of a row. -/
def badge (v : Fin r → ℝ) (x : Rows r J) : Rows r (J + 1) := (vecCons 0 x.1, vecCons v x.2)

theorem badge_probe (v : Fin r → ℝ) (x : Rows r J) (j : ℕ) (s a : Fin (J + 1) → Fin r → ℝ) :
    probe (j + 1) s a (badge v x) = probe j (fun i => s i.succ) (fun i => a i.succ) x + a 0 ⬝ᵥ v := by
  have h1 (i : Fin J) : Access.cut (j + 1) (badge v x).1 i.succ = Access.cut j x.1 i := by simp [Access.cut, badge]
  have h2 (i : Fin J) : Access.cut (j + 1 + 1) (badge v x).2 i.succ = Access.cut (j + 1) x.2 i := by simp [Access.cut, badge]
  have h3 : Access.cut (j + 1) (badge v x).1 0 = 0 := by simp [Access.cut, badge]
  have h4 : Access.cut (j + 1 + 1) (badge v x).2 0 = v := by simp [Access.cut, badge]
  simp only [probe]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, h3, h4, dotProduct_zero, zero_add]
  simp only [h1, h2]
  ring

theorem badge_tail (v : Fin r → ℝ) (x : Rows r J) (i : ℕ) :
    ∑ j : Fin (J + 1), (if i + 1 < j.1 then (badge v x).2 j else 0) = ∑ j : Fin J, if i < j.1 then x.2 j else 0 := by
  rw [Fin.sum_univ_succ]; simp [badge]

theorem badge_all (v : Fin r → ℝ) (x : Rows r J) : ∑ j : Fin (J + 1), (if 0 < j.1 then (badge v x).2 j else 0) = Access.disp x := by
  rw [Fin.sum_univ_succ]; simp [badge, Access.disp]

theorem badge_exit (u : ℝ) (v : Fin r → ℝ) (x : Rows r J) : exit u (badge v x) = toLp 2 (Access.out u x) := by
  rw [exit, badge_all, Access.out, Access.incr, Fin.sum_univ_succ]; simp [badge]

theorem badge_norm {v : Fin r → ℝ} (hv : ‖v‖ ≤ 1) (x : Rows r J) : ‖badge v x‖ ^ 2 ≤ ‖x‖ ^ 2 + 1 := by
  have h1 : ‖badge v x‖ ≤ max 1 ‖x‖ := by
    have h0 : (0:ℝ) ≤ max 1 ‖x‖ := zero_le_one.trans (le_max_left _ _)
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun j => ?_) ((pi_norm_le_iff_of_nonneg h0).2 fun j => ?_)
    · refine Fin.cases ?_ (fun i => ?_) j
      · simp [badge]
      · exact ((norm_le_pi_norm x.1 i).trans (norm_fst_le x)).trans (le_max_right _ _)
    · refine Fin.cases ?_ (fun i => ?_) j
      · exact hv.trans (le_max_left _ _)
      · exact ((norm_le_pi_norm x.2 i).trans (norm_snd_le x)).trans (le_max_right _ _)
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  rcases max_choice 1 ‖x‖ with h | h <;> rw [h] <;> nlinarith [sq_nonneg ‖x‖]

variable (Δ : Simplex r)

theorem vertex_sup (l : Fin (r + 1)) : ‖ofLp (Δ.v l)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (PiLp.norm_apply_le (Δ.v l) i).trans (Δ.vertex_le l)

theorem vertex_dot (l : Fin (r + 1)) : ofLp (Δ.v l) ⬝ᵥ ofLp (Δ.v l) ≤ 1 := by
  have h1 : ofLp (Δ.v l) ⬝ᵥ ofLp (Δ.v l) = ‖Δ.v l‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, _root_.sq]
  rw [h1]
  exact pow_le_one₀ (norm_nonneg _) (Δ.vertex_le l)

section Main
variable {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {b : ℕ → Fin r → ℝ} {p s : ℕ → ℕ}
  (ℓ : Fin n → Fin (r + 1))

/-- Combinations of the indicators of the labels are known. -/
theorem span_label {K₀ : ℕ} (h : ∀ l, (sim q ξ K₀).1 *ᵥ (fun i => if ℓ i = l then (1:ℝ) else 0) = fun i => if ℓ i = l then (1:ℝ) else 0)
    (β : Fin (r + 1) → ℝ) : (sim q ξ K₀).1 *ᵥ (fun i => β (ℓ i)) = fun i => β (ℓ i) := by
  have e : (fun i => β (ℓ i)) = ∑ l, β l • fun i => if ℓ i = l then (1:ℝ) else 0 := by
    funext i; simp
  rw [e, mulVec_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [mulVec_smul, h]

/-- The row with its label. -/
def rowAt (J : ℕ) (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (b : ℕ → Fin r → ℝ) (p s : ℕ → ℕ) (i : Fin n) : Rows r (J + 1) :=
  badge (ofLp (Δ.v (ℓ i))) (gains J ξ b p i, shifts J q ξ b s i)

/-- The covariances after the slot of the label and `j` groups. -/
def sched (b : ℕ → Fin r → ℝ) (p : ℕ → ℕ) (j : ℕ) : Mt r := ∑ k ∈ Finset.range (p (j - 1)), vecMulVec (b k) (b k)

theorem nearly (hn : 0 < n) (h0 : 0 < τ) (h1 : τ ≤ 1) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hJ : 0 < J) (hpJ : p J = N) (hsJ : s J = N) (hK : ∀ j < J, Known q (p j) (s (j + 1)))
    {K₀ : ℕ} (hK0 : Known q 0 K₀) (hKN : K₀ ≤ N)
    (hspan : ∀ l, (sim q ξ K₀).1 *ᵥ (fun i => if ℓ i = l then (1:ℝ) else 0) = fun i => if ℓ i = l then (1:ℝ) else 0)
    {e : ℝ} (he : 0 ≤ e) (hmass : ∀ i < J, ∑ k ∈ Finset.Ico (s (i + 1)) (p (i + 1)), b k ⬝ᵥ b k ≤ e)
    {u : ℝ} (hu : |√(d / n) - u| ≤ τ) (hz : ∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k)
    {Y : Matrix (Fin n) (Fin r) ℝ} (hY : ∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k)
    {t τ₀ ε : ℝ} (hτ : τ ≤ τ₀) (hτ0 : 0 < τ₀) (hfreq : ∀ l, |(n:ℝ)⁻¹ * ∑ i, (if ℓ i = l then (1:ℝ) else 0) - ((r:ℝ) + 1)⁻¹| ≤ τ₀)
    (hloss : (n:ℝ)⁻¹ * ∑ i, ‖Δ.push t (ℓ i) (toLp 2 (Y i))‖ ^ 2 ≤ ε)
    (hsmall : 2 * ε + 2 * (2 * r * ((|u| + 2) ^ 2 + 1) * τ) ≤ τ₀) :
    Nearly Δ t u e (3 * r + 1) τ₀ J (sched b p) ((unif n).map (rowAt Δ ℓ J q ξ b p s)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hP := Access.unif_prob hn
  have hm : Measurable (rowAt Δ ℓ J q ξ b p s) := measurable_of_countable _
  have hS := Access.gram_schedule hp hp0 hpJ hb
  have hT0 : sched b p 0 = 0 := by simp [sched, hp0]
  have hT1 : sched b p 1 = 0 := by simp [sched, hp0]
  have hTs (j : ℕ) : sched b p (j + 1) = ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k) := rfl
  have hinv : τ₀⁻¹ ≤ τ⁻¹ := inv_anti₀ h0 hτ
  refine ⟨⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ⟨hT0, by rw [hTs]; exact hS.one, fun j hj => ?_⟩, hT1, fun f hf => ?_, ?_, ?_, ?_, ?_, fun l => ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [zero_add, hT0, hT1, sub_zero]; exact PosSemidef.zero
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      exact hS.mono i (by omega)
  · rw [integrable_map_measure hf.aestronglyMeasurable hm.aemeasurable]
    exact Integrable.of_finite
  · have h2 := Access.cells_bound hn h1 hG hb hp hs hp0 hs0 hpJ hsJ
    rw [cells, Access.integral_rows _ (by fun_prop)] at h2
    rw [Access.integral_rows _ (by fun_prop)]
    have h3 : (n:ℝ)⁻¹ * ∑ i, ‖rowAt Δ ℓ J q ξ b p s i‖ ^ 2 ≤ (n:ℝ)⁻¹ * ∑ i, (‖((gains J ξ b p i, shifts J q ξ b s i) : Rows r J)‖ ^ 2 + 1) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => badge_norm (vertex_sup Δ _) _) (by positivity)
    refine h3.trans ?_
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hn'.ne']
    linarith
  · intro j S a v θ hθ hSv ha
    have m1 : Measurable fun x : Rows r (J + 1) => Real.cos (θ + (probe j S a x + x.1 j ⬝ᵥ v)) := by unfold dotProduct; fun_prop
    have m2 : Measurable fun x : Rows r (J + 1) => Real.cos (θ + probe j S a x) := by fun_prop
    rw [Access.integral_rows _ m1, Access.integral_rows _ m2]
    refine Fin.cases ?_ (fun i => ?_) j
    · have h2 (i : Fin n) : (rowAt Δ ℓ J q ξ b p s i).1 0 = 0 := rfl
      simp only [h2, zero_dotProduct, add_zero, Fin.val_zero, zero_add, hT0, hT1, zero_mulVec, dotProduct_zero, neg_zero, zero_div, Real.exp_zero, one_mul, sub_self, abs_zero]
      exact hτ0.le
    · simp only [Fin.val_succ, rowAt, badge_probe]
      refine le_trans ?_ hτ
      refine tinted_test hn hG hb hp hs hp0 hs0 hpJ hsJ hK hK0 hKN (f := fun l => a 0 ⬝ᵥ ofLp (Δ.v (ℓ l)))
        (span_label ℓ hspan fun l => a 0 ⬝ᵥ ofLp (Δ.v l)) i (fun i => S i.succ) (fun i => a i.succ) v hθ ?_ ?_
      · rw [Fin.sum_univ_succ] at hSv
        linarith [Access.dot_nonneg' (S 0)]
      · rw [Fin.sum_univ_succ] at ha
        have h3 : (n:ℝ)⁻¹ * ((fun l => a 0 ⬝ᵥ ofLp (Δ.v (ℓ l))) ⬝ᵥ fun l => a 0 ⬝ᵥ ofLp (Δ.v (ℓ l))) ≤ a 0 ⬝ᵥ a 0 := by
          rw [inv_mul_le_iff₀ hn']
          have h4 : ∀ l ∈ (Finset.univ : Finset (Fin n)), (a 0 ⬝ᵥ ofLp (Δ.v (ℓ l))) * (a 0 ⬝ᵥ ofLp (Δ.v (ℓ l))) ≤ a 0 ⬝ᵥ a 0 := fun l _ => by
            rw [← _root_.sq]
            refine (Access.dot_sq_le _ _).trans ?_
            exact mul_le_of_le_one_right (Access.dot_nonneg' _) (vertex_dot Δ _)
          refine (Finset.sum_le_sum h4).trans ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith
  · intro i hi a
    have m1 : Measurable fun x : Rows r (J + 1) => (a ⬝ᵥ ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0) ^ 2 := by
      have h : Measurable fun x : Rows r (J + 1) => ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0 := by
        refine Finset.measurable_sum _ fun j _ => ?_
        split_ifs <;> fun_prop
      have h2 : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
      exact h2.comp h
    rw [Access.integral_rows _ m1]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp only [rowAt, badge_all]
      have h2 := Access.cells_disp hn hb hp hs hs0 hpJ hsJ hJ (Or.inl rfl) a (ξ := ξ) (q := q)
      rw [cells, Access.integral_rows _ (by unfold dotProduct; fun_prop), zero_smul] at h2
      rw [zero_add, hT1]
      linarith [mul_nonneg he (Access.dot_nonneg' a)]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0.ne'
      simp only [rowAt, Nat.succ_eq_add_one, badge_tail]
      have h2 := Access.cells_late hn hb hp hs hpJ hsJ (by omega) (hmass i (by omega)) a (ξ := ξ) (q := q)
      rw [cells, Access.integral_rows _ ?_] at h2
      · exact h2
      · have h : Measurable fun x : Rows r J => ∑ j : Fin J, if i < j.1 then x.2 j else 0 := by
          refine Finset.measurable_sum _ fun j _ => ?_
          split_ifs <;> fun_prop
        have h2 : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by unfold dotProduct; fun_prop
        exact h2.comp h
  · rw [Access.integral_rows _ (stray_cont Δ).measurable]
    have h2 (i : Fin n) : stray Δ (rowAt Δ ℓ J q ξ b p s i) = 0 := (stray_zero Δ).2 ⟨ℓ i, rfl⟩
    simp [h2]
  · have m1 : Continuous fun x : Rows r (J + 1) => bump Δ l (x.2 0) := (bump_cont Δ l).comp ((continuous_apply 0).comp continuous_snd)
    rw [Access.integral_rows _ m1.measurable]
    have h2 (i : Fin n) : bump Δ l ((rowAt Δ ℓ J q ξ b p s i).2 0) = if ℓ i = l then 1 else 0 := bump_v Δ l (ℓ i)
    simp only [h2]
    exact hfreq l
  · rw [Access.integral_rows _ (fault_cont Δ t u).measurable]
    have h2 (i : Fin n) : fault Δ t u (rowAt Δ ℓ J q ξ b p s i) ≤ 2 * ‖Δ.push t (ℓ i) (toLp 2 (Y i))‖ ^ 2 +
        2 * ((Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i)) ⬝ᵥ (Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i))) := by
      rw [fault_v Δ (j := ℓ i) rfl, rowAt, badge_exit]
      set o := Access.out u (gains J ξ b p i, shifts J q ξ b s i)
      have h3 := Δ.push_lip (t := t) (l := ℓ i) (toLp 2 o) (toLp 2 (Y i))
      have h4 : ‖(toLp 2 o : Ev r) - toLp 2 (Y i)‖ ^ 2 = (Y i - o) ⬝ᵥ (Y i - o) := by
        rw [norm_sub_rev, ← toLp_sub, EuclideanSpace.norm_sq_eq, dotProduct]
        exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, _root_.sq]
      rw [← h4]
      have h5 : ‖Δ.push t (ℓ i) (toLp 2 o)‖ ≤ ‖Δ.push t (ℓ i) (toLp 2 (Y i))‖ + ‖(toLp 2 o : Ev r) - toLp 2 (Y i)‖ := by
        have := norm_sub_norm_le (Δ.push t (ℓ i) (toLp 2 o)) (Δ.push t (ℓ i) (toLp 2 (Y i)))
        linarith
      refine (pow_le_pow_left₀ (norm_nonneg _) h5 2).trans ?_
      nlinarith [sq_nonneg (‖Δ.push t (ℓ i) (toLp 2 (Y i))‖ - ‖(toLp 2 o : Ev r) - toLp 2 (Y i)‖)]
    have h3 := output_gap hn h0 h1 hG hb hp hs hp0 hs0 hpJ hsJ hu hz hY
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h2 i) (by positivity)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    have h4 := mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hn'.le)
    rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul] at h4
    linarith

/-- **A good transcript that reads the labels has an output with a positive loss.** -/
theorem loss_floor (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu0 : 0 ≤ u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ τ > 0, τ ≤ 1 / 2 ∧ ∃ ε > 0, ∀ (n d N : ℕ) (q : ℕ → Query (Fin n) (Fin d)) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ))
      (b : ℕ → Fin r → ℝ) (Y : Matrix (Fin n) (Fin r) ℝ) (ℓ : Fin n → Fin (r + 1)) (K₀ : ℕ), 0 < n → Good q N τ ξ →
      |√(d / n) - u| ≤ τ → ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1 →
      (∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k) → (∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k) →
      Known q 0 K₀ → K₀ ≤ N → (∀ l, (sim q ξ K₀).1 *ᵥ (fun i => if ℓ i = l then (1:ℝ) else 0) = fun i => if ℓ i = l then (1:ℝ) else 0) →
      (∀ l, |(n:ℝ)⁻¹ * ∑ i, (if ℓ i = l then (1:ℝ) else 0) - ((r:ℝ) + 1)⁻¹| ≤ τ) →
      ε < (n:ℝ)⁻¹ * ∑ i, ‖Δ.push t (ℓ i) (toLp 2 (Y i))‖ ^ 2 := by
  obtain ⟨e, he, hno⟩ := slack_exists Δ hr Z hu0 hd
  obtain ⟨L, hL⟩ := exists_nat_ge ((r : ℝ) / e)
  obtain ⟨τ₀, hτ0, hno'⟩ := no_chart Δ (J := 3 * L + 3) (t := t) (u := u) (e := e) (fun T ρ => hno _ T ρ (by omega)) (3 * r + 1)
  set c : ℝ := 2 * r * ((|u| + 2) ^ 2 + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨min (min τ₀ (1 / 2)) (τ₀ / (4 * (c + 1))), by positivity, (min_le_left _ _).trans (min_le_right _ _), τ₀ / 4, by positivity,
    fun n d N q ξ b Y ℓ K₀ hn hG hu hb hz hY hK0 hKN hspan hfreq => ?_⟩
  set τ := min (min τ₀ (1 / 2)) (τ₀ / (4 * (c + 1))) with hτ
  have h1 : 0 < τ := by positivity
  have h2 : τ ≤ τ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have h3 : τ ≤ 1 := ((min_le_left _ _).trans (min_le_right _ _)).trans (by norm_num)
  have h4 : τ * (4 * (c + 1)) ≤ τ₀ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  by_contra hcon
  push Not at hcon
  let g : ℕ → ℝ := fun k => b k ⬝ᵥ b k
  have hg : ∀ k, 0 ≤ g k := fun k => Access.dot_nonneg' _
  have hgs : ∑ k ∈ Finset.range N, g k ≤ ((L + 1 : ℕ) : ℝ) * e := by
    have h4 : ∑ k ∈ Finset.range N, g k = r := by
      simp only [g, dotProduct]
      rw [Finset.sum_comm]
      have h5 : ∀ l : Fin r, ∑ k ∈ Finset.range N, b k l * b k l = 1 := fun l => by
        simpa [_root_.sq] using Access.gram_entry hb l
      simp [h5]
    rw [h4]
    rw [div_le_iff₀ he] at hL
    push_cast
    linarith
  refine hno' τ₀ hτ0 le_rfl _ _ (nearly Δ ℓ (J := 3 * L + 3) (e := e) (p := Access.gainCut g N e) (s := Access.shiftCut g N e) hn h1 h3 hG hb
    (Access.gain_mono he.le) (Access.shift_mono he.le) Access.gain_zero Access.shift_zero (by omega)
    (Access.gain_last hg (Nat.succ_ne_zero L) hgs) (Access.shift_last hg (Nat.succ_ne_zero L) hgs)
    (fun j _ => Access.known_of_le q (Access.shift_known j)) hK0 hKN hspan he.le (fun i _ => Access.late_weight hg he.le (i + 1)) hu hz hY h2 hτ0
    (fun l => (hfreq l).trans h2) hcon ?_)
  rw [← hc]
  nlinarith
end Main
end Multi
#print axioms Multi.loss_floor
