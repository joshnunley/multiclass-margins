import Bands.MassLimit
import Bands.PriceOrder
import Bands.Dyadic

/-! The dyadic price keeps a positive integral at every horizon. -/

noncomputable section
open MeasureTheory Set Filter Finset
namespace Band

variable {T : ℝ} {L : List (ℝ × ℝ)} {f : ℝ → ℝ}

/-- Multiplying the price multiplies the answer. -/
lemma answer_smul {c : ℝ} (hc : 0 < c) (L : List (ℝ × ℝ)) :
    answer (L.map fun s => (s.1, c * s.2)) = fun x => c * answer L x := by
  cases L with
  | nil => funext x; simp [answer]
  | cons s L =>
    simp only [List.map_cons, answer]
    have e : base (c * s.2) 1 = fun x => c * base s.2 1 x := by funext x; simp [base, mul_assoc]
    rw [e, heat_smul, evolve_smul hc]

lemma steps_smul {c p : ℝ} (hc : 0 < c) (h : Steps p L) :
    Steps (c * p) (L.map fun s => (s.1, c * s.2)) := by
  induction L generalizing p with
  | nil => trivial
  | cons s L ih =>
    exact ⟨h.1, mul_pos hc h.2.1, mul_le_mul_of_nonneg_left h.2.2.1 hc.le, ih h.2.2.2⟩

lemma span_smul (c : ℝ) (L : List (ℝ × ℝ)) : span (L.map fun s => (s.1, c * s.2)) = span L := by
  induction L with
  | nil => rfl
  | cons s L ih => simp [ih]

lemma budget_smul (c : ℝ) (L : List (ℝ × ℝ)) :
    budget (L.map fun s => (s.1, c * s.2)) = c * budget L := by
  induction L with
  | nil => simp
  | cons s L ih => simp [ih]; ring

/-- A positive nonincreasing list of stages with any budget can be normalized. -/
lemma normalize {c p t : ℝ} (hp : 0 < p) (ht : 0 < t) (hL : Steps p L) (hT : t + span L = T)
    (hc : 0 < c) (hB : t * p + budget L ≤ c) : mass (answer ((t, p) :: L)) / c ≤ horizonMass T := by
  have hc' : 0 < c⁻¹ := inv_pos.2 hc
  have h1 : IsPrice T (((t, p) :: L).map fun s => (s.1, c⁻¹ * s.2)) := by
    refine isPrice_cons ht (mul_pos hc' hp) (steps_smul hc' hL) (by rw [span_smul, hT]) ?_
    rw [budget_smul]
    have : t * (c⁻¹ * p) + c⁻¹ * budget L = (t * p + budget L) / c := by field_simp
    simp only
    rw [this]
    exact (div_le_one hc).2 hB
  have h2 := mass_le_horizon h1
  rwa [answer_smul hc', mass, integral_const_mul, ← div_eq_inv_mul] at h2

/-- Stages `[2 ^ i, 2 ^ (i + 1))` with price `r ^ (5 i)`, for `n` values of `i` from `j` on. -/
def dyad (r : ℝ) : ℕ → ℕ → List (ℝ × ℝ)
  | 0, _ => []
  | n + 1, j => (2 ^ j, r ^ (5 * j)) :: dyad r n (j + 1)

section
variable {r : ℝ}

lemma dyad_steps (hr : 0 < r) (hr1 : r ≤ 1) (n j : ℕ) : Steps (r ^ (5 * j)) (dyad r n j) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    exact ⟨by positivity, by positivity, le_rfl,
      (ih (j + 1)).weaken (pow_le_pow_of_le_one hr.le hr1 (by omega))⟩

lemma dyad_span (r : ℝ) (n j : ℕ) : span (dyad r n j) = 2 ^ (j + n) - 2 ^ j := by
  induction n generalizing j with
  | zero => simp [dyad]
  | succ n ih =>
    rw [dyad, span_cons, ih, show j + 1 + n = j + (n + 1) by ring]
    simp only; ring

lemma dyad_budget (he : r ^ 4 = 1 / 2) (n j : ℕ) :
    budget (dyad r n j) = ∑ i ∈ range n, r ^ (j + i) := by
  induction n generalizing j with
  | zero => simp [dyad]
  | succ n ih =>
    rw [dyad, budget_cons, ih, sum_range_succ', add_comm]
    have h1 : (2 : ℝ) ^ j * r ^ (5 * j) = r ^ (j + 0) := by
      have : r ^ (5 * j) = r ^ j * (r ^ 4) ^ j := by rw [← pow_mul, ← pow_add]; ring_nf
      rw [this, he, add_zero, one_div, inv_pow]; field_simp
    simp only
    rw [h1]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega

/-- The loss at the drop after a stage of length `2 ^ j` entered with total integral `M`. -/
lemma dyad_loss (hr : 0 < r) (he : r ^ 4 = 1 / 2) (j : ℕ) (hf : Profile f) :
    mass f - mass (drop (1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j)) (heat (2 ^ j) f)) ≤
      mass f ^ 2 * r ^ j / 3 := by
  have hr1 : r < 6 / 7 := quarter_root he
  have hr2 : 5 / 6 < r := by
    by_contra! h
    have := pow_le_pow_left₀ hr.le h 4
    rw [he] at this; norm_num at this
  have ht : (0 : ℝ) < 2 ^ j := by positivity
  have hM := mass_nonneg hf
  have hrj : 0 < r ^ j := by positivity
  have h2 : (2 : ℝ) ^ j = 1 / (r ^ j) ^ 4 := by
    rw [← pow_mul, mul_comm, pow_mul, he, one_div, one_div, inv_pow, inv_inv]
  have hd : 1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j) ≤ 1.4 / (r ^ j) ^ 5 := by
    have e1 : r ^ (5 * (j + 1)) = (r ^ j) ^ 5 * r ^ 5 := by rw [← pow_mul, ← pow_add]; ring_nf
    have e2 : r ^ (5 * j) = (r ^ j) ^ 5 := by rw [← pow_mul]; ring_nf
    have e3 : r ^ 5 = r / 2 := by rw [pow_succ, he]; ring
    have h3 : 1 / (r / 2) ≤ 2.4 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have e4 : 1 / ((r ^ j) ^ 5 * (r / 2)) - 1 / (r ^ j) ^ 5 = (1 / (r / 2) - 1) / (r ^ j) ^ 5 := by
      field_simp
    rw [e1, e2, e3, e4]
    gcongr
    linarith
  have hd0 : 0 ≤ 1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j) :=
    drop_size (by positivity) (pow_le_pow_of_le_one hr.le (by linarith) (by omega))
  have hh := hf.heat ht.le
  have hH : ∀ x, heat (2 ^ j) f x ≤ 0.4 * mass f * (r ^ j) ^ 2 := by
    intro x
    refine (heat_le hf ht x).trans ?_
    rw [mul_comm (0.4 : ℝ), mul_assoc (mass f)]
    refine mul_le_mul_of_nonneg_left ?_ hM
    rw [inv_le_comm₀ (by positivity) (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [h2]
    have := Real.pi_gt_d2
    have e : (0.4 * (r ^ j) ^ 2)⁻¹ ^ 2 = 6.25 * (1 / (r ^ j) ^ 4) := by field_simp; norm_num
    rw [e]
    refine mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hl := drop_loss hd0 (L := mass f * (4 * 2 ^ j)⁻¹) (by positivity) hh hH (heat_slope hf ht)
  rw [heat_mass hf] at hl
  refine hl.trans ?_
  calc 2 * (0.4 * mass f * (r ^ j) ^ 2) *
        ((1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j)) * (mass f * (4 * 2 ^ j)⁻¹))
      ≤ 2 * (0.4 * mass f * (r ^ j) ^ 2) * (1.4 / (r ^ j) ^ 5 * (mass f * (4 * 2 ^ j)⁻¹)) := by
        gcongr
    _ = 0.28 * (mass f ^ 2 * r ^ j) := by rw [h2]; field_simp; ring
    _ ≤ _ := by
        have : 0 ≤ mass f ^ 2 * r ^ j := by positivity
        linarith

/-- One more stage of the dyadic price. -/
lemma dyad_evolve (n j : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    evolve (dyad r (n + 1) j) p f =
      evolve (dyad r n (j + 1)) (r ^ (5 * j)) (heat (2 ^ j) (drop (1 / r ^ (5 * j) - 1 / p) f)) := by
  rw [dyad, evolve_cons]

lemma dyad_mass (hr : 0 < r) (he : r ^ 4 = 1 / 2) (n j : ℕ) (hf : Profile f) (h0 : 0 < mass f)
    (h1 : mass f ≤ 2 / 3) :
    0 < mass (evolve (dyad r n (j + 1)) (r ^ (5 * j)) (heat (2 ^ j) f)) ∧
      1 / mass (evolve (dyad r n (j + 1)) (r ^ (5 * j)) (heat (2 ^ j) f)) ≤
        1 / mass f + 3 / 7 * ∑ i ∈ range n, r ^ (j + i) := by
  have hr1 : r < 6 / 7 := quarter_root he
  induction n generalizing j f with
  | zero =>
    rw [dyad, evolve, heat_mass hf]
    simpa using h0
  | succ n ih =>
    have hd0 : 0 ≤ 1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j) :=
      drop_size (by positivity) (pow_le_pow_of_le_one hr.le (by linarith) (by omega))
    have hg := (hf.heat (t := 2 ^ j) (by positivity)).drop hd0
    have hj : r ^ j ≤ 1 := pow_le_one₀ hr.le (by linarith)
    obtain ⟨h2, h3⟩ := survives_drop h0 h1 (by positivity) hj (dyad_loss hr he j hf)
    have h4 := (drop_mass_le hd0 (hf.heat (t := 2 ^ j) (by positivity))).trans
      ((heat_mass hf _).le.trans h1)
    rw [dyad_evolve]
    generalize drop (1 / r ^ (5 * (j + 1)) - 1 / r ^ (5 * j)) (heat (2 ^ j) f) = g at *
    obtain ⟨h5, h6⟩ := ih (j + 1) hg h2 h4
    refine ⟨h5, h6.trans ?_⟩
    rw [sum_range_succ', add_zero]
    have e : ∑ i ∈ range n, r ^ (j + 1 + i) = ∑ i ∈ range n, r ^ (j + (i + 1)) :=
      sum_congr rfl fun i _ => by congr 1; omega
    rw [e]
    linarith

end

/-- The total integral of the initial profile. -/
lemma base_mass : mass (base 1 1) = 2 / 3 := by
  have h1 : ∀ x ∈ Ioi (0 : ℝ) \ Ioc 0 1, base 1 1 x = 0 := by
    intro x hx
    refine base_eq_zero ?_
    have : ¬ x ≤ 1 := fun h => hx.2 ⟨hx.1, h⟩
    exact (not_le.1 this).le.trans (le_abs_self x)
  have h2 : ∀ x ∈ Ioc (0 : ℝ) 1, base 1 1 x = (1 - x) ^ 2 := by
    intro x hx
    rw [base_eq_of_le (by rw [abs_of_pos hx.1]; exact hx.2), abs_of_pos hx.1, one_mul]
  rw [mass_half (base_profile zero_le_one zero_le_one),
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self h1,
    setIntegral_congr_fun measurableSet_Ioc h2, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x => x ^ 2) 1]
  norm_num

lemma dyad_horizon {r : ℝ} (hr : 0 < r) (he : r ^ 4 = 1 / 2) (n : ℕ) :
    1 / 36 ≤ horizonMass (2 ^ (n + 1)) := by
  have hr1 : r < 6 / 7 := quarter_root he
  have hb := base_profile zero_le_one zero_le_one (p := 1) (r := 1)
  have hh := hb.heat zero_le_one
  have h1 := dyad_mass hr he n 0 hh (by rw [heat_mass hb, base_mass]; norm_num)
    (by rw [heat_mass hb, base_mass])
  have h2 : answer ((1, 1) :: dyad r (n + 1) 0) =
      evolve (dyad r n (0 + 1)) (r ^ (5 * 0)) (heat (2 ^ 0) (heat 1 (base 1 1))) := by
    rw [answer, dyad_evolve, mul_zero, pow_zero, sub_self, drop_zero]
  rw [← h2, heat_mass hb, base_mass] at h1
  have h3 := geometric_seven hr.le he n
  have h4 : 1 / mass (answer ((1, 1) :: dyad r (n + 1) 0)) ≤ 9 / 2 := by
    refine h1.2.trans ?_
    simp only [zero_add]
    linarith
  have h5 := (div_le_iff₀ h1.1).1 h4
  have h6 := normalize (T := 2 ^ (n + 1)) (c := 8) one_pos one_pos
    ((dyad_steps hr (by linarith) (n + 1) 0).weaken (by simp)) (by rw [dyad_span]; simp)
    (by norm_num) (by
      rw [dyad_budget he]
      simp only [zero_add]
      linarith [geometric_seven hr.le he (n + 1)])
  linarith

/-- The constant is at least one thirty-sixth. -/
theorem limitMass_ge : 1 / 36 ≤ limitMass := by
  obtain ⟨r, hr, he⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 4 = 1 / 2 :=
    ⟨(1 / 2 : ℝ) ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num⟩
  refine le_ciInf fun T => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T : ℝ) one_lt_two
  have h0 : (0 : ℝ) < T := one_pos.trans_le T.2
  refine (dyad_horizon hr he n).trans (horizonMass_anti h0 (by simp) ?_)
  rw [pow_succ]; linarith

end Band
