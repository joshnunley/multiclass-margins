import Bands.Stable
import Bands.Success
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Stable targets outside the band. A coordinate is moved out of the band to a side that depends on
a cut point. The cut avoids the atoms of the limiting row law, so few rows are close to it. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- Move `x` out of `(-a, a)`, upward when `t ≤ x` and downward otherwise. -/
def evade (a t x : ℝ) : ℝ := if t ≤ x then max x a else min x (-a)

lemma measurable_evade (a t : ℝ) : Measurable (evade a t) :=
  Measurable.ite measurableSet_Ici (measurable_id.max measurable_const)
    (measurable_id.min measurable_const)

lemma evade_out {a : ℝ} (t x : ℝ) : a ≤ |evade a t x| := by
  unfold evade
  split_ifs
  · exact (le_max_right x a).trans (le_abs_self _)
  · refine le_trans ?_ (neg_le_abs _)
    linarith [min_le_right x (-a)]

lemma evade_near {a t : ℝ} (ht : 0 ≤ t) (hta : t ≤ a / 2) (x : ℝ) :
    (x - evade a t x) ^ 2 ≤ 9 * inside a x := by
  have key : |x - evade a t x| ≤ 3 * max (a - |x|) 0 := by
    have h0 := le_max_right (a - |x|) 0
    have h1 := le_max_left (a - |x|) 0
    unfold evade
    split_ifs with h
    · rw [abs_of_nonneg (ht.trans h)] at h0 h1 ⊢
      rw [abs_sub_comm, abs_of_nonneg (by linarith [le_max_left x a])]
      rcases max_cases x a with ⟨h2, -⟩ | ⟨h2, -⟩ <;> rw [h2] <;> linarith
    · rw [abs_of_nonneg (by linarith [min_le_left x (-a)])]
      rcases min_cases x (-a) with ⟨h2, -⟩ | ⟨h2, h3⟩ <;> rw [h2]
      · linarith
      · rcases le_total 0 x with h4 | h4
        · rw [abs_of_nonneg h4] at h0 h1 ⊢; linarith [not_le.1 h]
        · rw [abs_of_nonpos h4] at h0 h1 ⊢; linarith
  rw [← sq_abs]
  calc |x - evade a t x| ^ 2 ≤ (3 * max (a - |x|) 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) key 2
    _ = _ := by rw [inside]; ring

lemma evade_side {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hta : t ≤ a / 2) {x y : ℝ} (hx : t ≤ x)
    (hy : y < t) : (evade a t x - evade a t y) ^ 2 ≤ 2 * (x - y) ^ 2 + 18 * a ^ 2 := by
  have h1 : evade a t x = max x a := if_pos hx
  have h2 : evade a t y = min y (-a) := if_neg (not_le.2 hy)
  have h3 : 0 ≤ evade a t x - evade a t y := by
    rw [h1, h2]; linarith [le_max_right x a, min_le_right y (-a)]
  have h4 : evade a t x - evade a t y ≤ (x - y) + 3 * a := by
    rw [h1, h2]
    rcases max_cases x a with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rcases min_cases y (-a) with ⟨h6, -⟩ | ⟨h6, -⟩ <;>
      rw [h5, h6] <;> linarith
  calc _ ≤ ((x - y) + 3 * a) ^ 2 := pow_le_pow_left₀ h3 h4 2
    _ ≤ _ := by nlinarith [sq_nonneg ((x - y) - 3 * a)]

/-- Two numbers on the same side of the cut stay as close as they are. -/
lemma evade_same {a t x y : ℝ} (h : t ≤ x ↔ t ≤ y) : (evade a t x - evade a t y) ^ 2 ≤ (x - y) ^ 2 := by
  rw [← sq_abs, ← sq_abs (x - y)]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  unfold evade
  by_cases hx : t ≤ x
  · rw [if_pos hx, if_pos (h.1 hx)]; exact abs_max_sub_max_le_abs x y a
  · rw [if_neg hx, if_neg (fun hy => hx (h.2 hy))]
    have := abs_min_sub_min_le_max x (-a) y (-a)
    rwa [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at this

lemma evade_step {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hta : t ≤ a / 2) (hs : 0 < s) (x y : ℝ) :
    (evade a t x - evade a t y) ^ 2 ≤ (2 + 18 * a ^ 2 / s ^ 2) * (x - y) ^ 2 +
      18 * a ^ 2 * (if |x - t| ≤ s then 1 else 0) := by
  have h0 : 0 ≤ 18 * a ^ 2 / s ^ 2 * (x - y) ^ 2 := by positivity
  have h1 : (0 : ℝ) ≤ if |x - t| ≤ s then 1 else 0 := by split_ifs <;> norm_num
  have h2 : 0 ≤ 18 * a ^ 2 * (if |x - t| ≤ s then 1 else 0 : ℝ) := by positivity
  by_cases h : t ≤ x ↔ t ≤ y
  · linarith [evade_same (a := a) h, sq_nonneg (x - y)]
  · have h3 : (evade a t x - evade a t y) ^ 2 ≤ 2 * (x - y) ^ 2 + 18 * a ^ 2 ∧ |x - t| ≤ |x - y| := by
      by_cases hx : t ≤ x
      · have hy : y < t := not_le.1 fun hy => h ⟨fun _ => hy, fun _ => hx⟩
        refine ⟨evade_side ha ht hta hx hy, ?_⟩
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · have hy : t ≤ y := by
          by_contra hy; exact h ⟨fun h => absurd h hx, fun h => absurd h hy⟩
        have h4 := evade_side ha ht hta hy (not_le.1 hx)
        have hx := not_le.1 hx
        refine ⟨by nlinarith [h4], ?_⟩
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    by_cases h5 : |x - t| ≤ s
    · rw [if_pos h5]; linarith [h3.1]
    · have h6 : s ^ 2 ≤ (x - y) ^ 2 := by
        rw [← sq_abs (x - y)]
        exact pow_le_pow_left₀ hs.le ((not_le.1 h5).le.trans h3.2) 2
      have h7 : 18 * a ^ 2 ≤ 18 * a ^ 2 / s ^ 2 * (x - y) ^ 2 := by
        calc 18 * a ^ 2 = 18 * a ^ 2 / s ^ 2 * s ^ 2 := by field_simp
          _ ≤ _ := by gcongr
      linarith [h3.1]

/-- The targets for all rows. -/
def evades (a t : ℝ) {n : ℕ} (M : Mat n 1) : Mat n 1 := fun i j => evade a t (M i j)

lemma measurable_evades (a t : ℝ) (n : ℕ) : Measurable (evades a t : Mat n 1 → Mat n 1) :=
  measurable_matrix fun i j => (measurable_evade a t).comp (measurable_entry measurable_id i j)

/-- The number of rows near the cut. -/
def hits (t s : ℝ) {n : ℕ} (M : Mat n 1) : ℝ := ∑ i, if |M i 0 - t| ≤ s then 1 else 0

lemma evades_dist {a t s : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hta : t ≤ a / 2) (hs : 0 < s) {n : ℕ}
    (M M' : Mat n 1) : ‖evades a t M - evades a t M'‖ ^ 2 ≤
      (2 + 18 * a ^ 2 / s ^ 2) * ‖M - M'‖ ^ 2 + 18 * a ^ 2 * hits t s M := by
  rw [norm_sq, norm_sq, hits, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  exact evade_step ha ht hta hs _ _

/-- The targets fit rows whose law is close to a law outside the band. -/
lemma evades_close {a t ε : ℝ} (ht : 0 ≤ t) (hta : t ≤ a / 2) (hε : 0 < ε) {n : ℕ} (hn : 0 < n)
    {ν : Measure (Fin 1 → ℝ)} (hν : ∀ᵐ x ∂ν, a ≤ |x 0|) {M : Mat n 1}
    (hM : W2 (rowLaw M) ν < ENNReal.ofReal ε) : ‖M - evades a t M‖ ≤ 3 * ε * √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [W2_symm] at hM
  have h1 := inside_small hε hν hM
  have hc : Continuous fun x : Fin 1 → ℝ => inside a (x 0) :=
    (inside_cont a).comp (continuous_apply 0)
  rw [rowLaw, integral_map (measurable_of_countable _).aemeasurable hc.aestronglyMeasurable,
    integral_unif, inv_mul_le_iff₀ hn'] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq, mul_pow, Real.sq_sqrt hn'.le]
  calc ∑ i, ∑ j, (M - evades a t M) i j ^ 2 ≤ ∑ i, 9 * inside a (M i 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Fin.sum_univ_one]; exact evade_near ht hta _
    _ = 9 * ∑ i, inside a (M i 0) := by rw [Finset.mul_sum]
    _ ≤ 9 * (n * ε ^ 2) := by gcongr
    _ = _ := by ring

/-- Few rows are near a point without mass in the limiting law. -/
lemma few_hits {ν : Measure (Fin 1 → ℝ)} [IsFiniteMeasure ν] {t : ℝ} (ht : ν {x | x 0 = t} = 0)
    {θ : ℝ} (hθ : 0 < θ) : ∃ s > 0, ∃ ε > 0, ∀ n : ℕ, 0 < n → ∀ M : Mat n 1,
      W2 (rowLaw M) ν < ENNReal.ofReal ε → hits t s M ≤ θ * n := by
  -- a neighborhood of the cut with small mass
  have h1 : Tendsto (fun k : ℕ => ν {x | |x 0 - t| ≤ 1 / ((k : ℝ) + 1)}) atTop (𝓝 0) := by
    have hm : ∀ k : ℕ, MeasurableSet {x : Fin 1 → ℝ | |x 0 - t| ≤ 1 / ((k : ℝ) + 1)} := fun k =>
      measurableSet_le (by fun_prop) measurable_const
    have ha : Antitone fun k : ℕ => {x : Fin 1 → ℝ | |x 0 - t| ≤ 1 / ((k : ℝ) + 1)} := by
      intro i j hij x hx
      exact le_trans (Set.mem_ofPred_eq ▸ hx) (Nat.one_div_le_one_div hij)
    have h2 := tendsto_measure_iInter_atTop (μ := ν) (fun k => (hm k).nullMeasurableSet) ha
      ⟨0, measure_ne_top _ _⟩
    have h3 : (⋂ k : ℕ, {x : Fin 1 → ℝ | |x 0 - t| ≤ 1 / ((k : ℝ) + 1)}) = {x | x 0 = t} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h4 : |x 0 - t| ≤ 0 := ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat h
        linarith [abs_nonpos_iff.1 h4]
      · intro h k; rw [h, sub_self, abs_zero]; positivity
    rwa [h3, ht] at h2
  obtain ⟨k, hk⟩ := ((ENNReal.tendsto_nhds_zero.1 h1) (ENNReal.ofReal (θ / 16))
    (ENNReal.ofReal_pos.2 (by positivity))).exists
  set s := 1 / ((k : ℝ) + 1) / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs2 : 1 / ((k : ℝ) + 1) = 2 * s := by rw [hs]; ring
  rw [hs2] at hk
  set F : (Fin 1 → ℝ) → ℝ := fun x => max (2 * s - |x 0 - t|) 0 ^ 2 with hF
  have hFm : Measurable F := by rw [hF]; fun_prop
  have hF0 : ∀ x, 0 ≤ F x := fun x => sq_nonneg _
  have hFl : ∀ x y, F x ≤ 2 * F y + 2 * ((x - y) ⬝ᵥ (x - y)) := by
    intro x y
    have e : (x - y) ⬝ᵥ (x - y) = (x 0 - y 0) ^ 2 := by simp [dotProduct, sq]
    rw [e, hF]
    set p := max (2 * s - |x 0 - t|) 0 with hp
    set q := max (2 * s - |y 0 - t|) 0 with hq
    have h3 : p ≤ q + |x 0 - y 0| := by
      refine max_le ?_ (add_nonneg (le_max_right _ _) (abs_nonneg _))
      have h4 := le_max_left (2 * s - |y 0 - t|) 0
      have h5 := abs_sub_le (y 0) (x 0) t
      rw [abs_sub_comm (y 0) (x 0)] at h5
      linarith
    have h4 : 0 ≤ p := le_max_right _ _
    have h5 := pow_le_pow_left₀ h4 h3 2
    change p ^ 2 ≤ 2 * q ^ 2 + 2 * (x 0 - y 0) ^ 2
    rw [← sq_abs (x 0 - y 0)]
    nlinarith [sq_nonneg (q - |x 0 - y 0|)]
  refine ⟨s, hs0, √(θ / 4) * s, by positivity, fun n hn M hM => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := transfer hFm hF0 hFl (by positivity) hM
  rw [lintegral_rowLaw hn M hFm hF0] at h2
  have h3 : ∫⁻ x, ENNReal.ofReal (F x) ∂ν ≤ ENNReal.ofReal (4 * s ^ 2 * (θ / 16)) := by
    have h4 : ∀ x, ENNReal.ofReal (F x) ≤
        {x : Fin 1 → ℝ | |x 0 - t| ≤ 2 * s}.indicator (fun _ => ENNReal.ofReal (4 * s ^ 2)) x := by
      intro x
      by_cases hx : |x 0 - t| ≤ 2 * s
      · rw [Set.indicator_of_mem (by exact hx)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 : max (2 * s - |x 0 - t|) 0 ≤ 2 * s :=
          max_le (by linarith [abs_nonneg (x 0 - t)]) (by positivity)
        calc F x ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h5 2
          _ = _ := by ring
      · have h5 : F x = 0 := by
          rw [hF]; simp only
          rw [max_eq_right (by linarith [not_le.1 hx])]; norm_num
        rw [h5, ENNReal.ofReal_zero]; exact zero_le
    refine (lintegral_mono h4).trans ?_
    rw [lintegral_indicator_const (measurableSet_le (by fun_prop) measurable_const),
      ENNReal.ofReal_mul (p := 4 * s ^ 2) (by positivity)]
    gcongr
  have h5 : (n : ℝ)⁻¹ * ∑ i, F (M i) ≤ 2 * (4 * s ^ 2 * (θ / 16)) + 2 * (√(θ / 4) * s) ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h2.trans ?_)
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (q := 4 * s ^ 2 * (θ / 16)) (by norm_num)]
    refine add_le_add ?_ le_rfl
    rw [ENNReal.ofReal_ofNat]
    exact mul_le_mul_right h3 2
  rw [inv_mul_le_iff₀ hn', mul_pow, Real.sq_sqrt (by positivity)] at h5
  have h6 : s ^ 2 * hits t s M ≤ ∑ i, F (M i) := by
    rw [hits, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [mul_one]
      exact pow_le_pow_left₀ hs0.le (le_max_of_le_left (by linarith)) 2
    · rw [mul_zero]; exact hF0 _
  have h7 : s ^ 2 * hits t s M ≤ s ^ 2 * (θ * n) := by
    refine h6.trans (h5.trans (le_of_eq ?_)); ring
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- A cut point in `(0, a / 2)` without mass. -/
lemma exists_cut (ν : Measure (Fin 1 → ℝ)) [IsFiniteMeasure ν] {a : ℝ} (ha : 0 < a) :
    ∃ t, 0 ≤ t ∧ t ≤ a / 2 ∧ ν {x | x 0 = t} = 0 := by
  have h := Measure.countable_meas_level_set_pos (μ := ν) (g := fun x : Fin 1 → ℝ => x 0)
    (by fun_prop)
  obtain ⟨t, h1, h2⟩ := (Set.Countable.dense_compl ℝ h).exists_between (show (0 : ℝ) < a / 2 by positivity)
  refine ⟨t, h2.1.le, h2.2.le, ?_⟩
  by_contra hne
  exact h1 (pos_iff_ne_zero.2 hne)

end Band
