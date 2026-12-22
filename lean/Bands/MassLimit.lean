import Bands.CoverMass

/-! The largest total integral at a horizon, its monotonicity and its limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal
namespace Band

variable {S T : ℝ} {L : List (ℝ × ℝ)} {f : ℝ → ℝ}

/-- The total integrals of all prices at horizon `T`. -/
def masses (T : ℝ) : Set ℝ := {M | ∃ L, IsPrice T L ∧ M = mass (answer L)}

/-- The largest total integral at horizon `T`. -/
def horizonMass (T : ℝ) : ℝ := sSup (masses T)

/-- The limiting constant of the restricted capacity. -/
def limitMass : ℝ := ⨅ T : Ici (1 : ℝ), horizonMass T

/-- Cut a price at an inner time. -/
lemma IsPrice.cut (h : IsPrice T L) (hS : 0 < S) (hST : S < T) :
    ∃ M N p, IsPrice S M ∧ 0 < p ∧ N ≠ [] ∧ Steps p N ∧ span N = T - S ∧
      budget M + budget N = budget L ∧ p * S ≤ budget M ∧ (∀ s ∈ M, p ≤ s.2) ∧
      answer L = evolve N p (answer M) := by
  obtain ⟨t, p, L', rfl, ht, hp, hL, hT, hB⟩ := h.cases
  have h1 : Steps p ((t, p) :: L') := ⟨ht, hp, le_rfl, hL⟩
  obtain ⟨M, N, a1, a2, a3, a4, a5, a6, a7⟩ := Band.cut h1 hS (by rw [h.span_eq]; exact hST)
  rw [steps_append] at a4
  have hbM := a4.1.budget_ge
  match M, a1 with
  | (a, b) :: M', _ =>
    have hb := a4.1.2.1
    have hbp := a4.1.2.2.1
    have hpl := a4.1.last_pos hp
    have hbN := a4.2.budget_nonneg hpl
    rw [budget_append] at a6
    have hP : IsPrice S ((a, b) :: M') := isPrice_cons a4.1.1 hb a4.1.2.2.2
      (by rw [← a3, span_cons]) (by
        rw [← budget_cons (a, b)]; rw [← budget_cons (t, p)] at hB; linarith)
    refine ⟨(a, b) :: M', N, last p ((a, b) :: M'), hP, hpl, a2, a4.2, by rw [a5, h.span_eq], a6,
      by rw [← a3]; exact hbM, fun s hs => a4.1.last_le_mem hs, ?_⟩
    rw [answer_eq hp le_rfl, ← a7 _ (base_profile hp.le zero_le_one), evolve_append,
      answer_eq hb hbp]

lemma answer_mass_nonneg (h : IsPrice T L) : 0 ≤ mass (answer L) := mass_nonneg (answer_profile h)

lemma IsPrice.pos (h : IsPrice T L) : 0 < T := by
  obtain ⟨t, p, M, rfl, ht, hp, hM, hT, hB⟩ := h.cases
  linarith [hM.span_nonneg]

/-- A total integral obtained from a bound by a multiple of the envelope. -/
lemma mass_ofReal (hf : Profile f) : ENNReal.ofReal (mass f) = ∫⁻ x, ENNReal.ofReal (f x) :=
  ofReal_integral_eq_lintegral_ofReal hf.int (Eventually.of_forall hf.nonneg)

lemma masses_bdd (T : ℝ) : BddAbove (masses T) := by
  set B := ∫ g, (1 + 2 * (1 - g) ^ 2 + (1 - g) ^ 4 / 9) ∂gauss T with hB
  have hB0 : 0 ≤ B := integral_nonneg fun g => by positivity
  have hc : 0 ≤ max 1 (1 / T) := zero_le_one.trans (le_max_left _ _)
  refine ⟨max 1 (1 / T) * B, ?_⟩
  rintro _ ⟨L, hL, rfl⟩
  have hp := answer_profile hL
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc hB0), mass_ofReal hp]
  calc ∫⁻ x, ENNReal.ofReal (answer L x)
      ≤ ∫⁻ x, ENNReal.ofReal (max 1 (1 / T)) * ENNReal.ofReal (cover T x) :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul hc]
          exact ENNReal.ofReal_le_ofReal (answer_le_cover hL x)
    _ = ENNReal.ofReal (max 1 (1 / T)) * ∫⁻ x, ENNReal.ofReal (cover T x) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        rw [ENNReal.ofReal_mul hc]
        gcongr
        exact cover_lintegral_zero T

lemma mass_one (h : IsPrice 1 L) : mass (answer L) ≤ 8 := by
  have hp := answer_profile h
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num), mass_ofReal hp]
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
    (cover_bounds.1.trans (by simp))
  simpa using answer_le_cover h x

/-- A later horizon only decreases the integral. -/
lemma mass_cut (h : IsPrice T L) (hS : 0 < S) (hST : S ≤ T) :
    ∃ M, IsPrice S M ∧ budget M ≤ budget L ∧ mass (answer L) ≤ mass (answer M) := by
  rcases hST.eq_or_lt with rfl | hST
  · exact ⟨L, h, le_rfl, le_rfl⟩
  · obtain ⟨M, N, p, h1, h2, -, h3, -, h5, -, -, h4⟩ := h.cut hS hST
    refine ⟨M, h1, by linarith [h3.budget_nonneg h2], ?_⟩
    rw [h4]
    exact evolve_mass_le h3 (answer_profile h1)

theorem mass_le_eight (h : IsPrice T L) (hT : 1 ≤ T) : mass (answer L) ≤ 8 := by
  obtain ⟨M, h1, -, h2⟩ := mass_cut h one_pos hT
  exact h2.trans (mass_one h1)

/-- The constant price. -/
lemma constant_price (hT : 0 < T) : IsPrice T [(T, 1 / T)] := by
  refine isPrice_cons hT (by positivity) trivial (by simp) ?_
  rw [budget_nil, add_zero, mul_one_div_cancel hT.ne']

lemma masses_nonempty (hT : 0 < T) : (masses T).Nonempty := ⟨_, _, constant_price hT, rfl⟩

lemma mass_le_horizon (h : IsPrice T L) : mass (answer L) ≤ horizonMass T :=
  le_csSup (masses_bdd T) ⟨L, h, rfl⟩

lemma horizonMass_nonneg (hT : 0 < T) : 0 ≤ horizonMass T :=
  (answer_mass_nonneg (constant_price hT)).trans (mass_le_horizon (constant_price hT))

lemma horizonMass_le (hT : 1 ≤ T) : horizonMass T ≤ 8 := by
  refine csSup_le (masses_nonempty (by linarith)) ?_
  rintro _ ⟨L, hL, rfl⟩
  exact mass_le_eight hL hT

/-- The largest integral is nonincreasing in the horizon. -/
theorem horizonMass_anti : AntitoneOn horizonMass (Ioi 0) := by
  intro S hS T hT hST
  refine csSup_le (masses_nonempty hT) ?_
  rintro _ ⟨L, hL, rfl⟩
  obtain ⟨M, h1, -, h2⟩ := mass_cut hL hS hST
  exact h2.trans (mass_le_horizon h1)

lemma limit_bdd : BddBelow (range fun T : Ici (1 : ℝ) => horizonMass T) :=
  ⟨0, by rintro _ ⟨T, rfl⟩; exact horizonMass_nonneg (one_pos.trans_le T.2)⟩

lemma limitMass_le (hT : 0 < T) : limitMass ≤ horizonMass T := by
  have h : (1 : ℝ) ≤ max 1 T := le_max_left _ _
  exact (ciInf_le limit_bdd ⟨max 1 T, h⟩).trans
    (horizonMass_anti hT (mem_Ioi.2 (one_pos.trans_le h)) (le_max_right _ _))

lemma limitMass_nonneg : 0 ≤ limitMass :=
  le_ciInf fun T => horizonMass_nonneg (one_pos.trans_le T.2)

lemma limitMass_le_eight : limitMass ≤ 8 := (limitMass_le one_pos).trans (horizonMass_le le_rfl)

/-- The constant is the limit of the largest integral as the horizon grows. -/
theorem horizonMass_tendsto : Tendsto horizonMass atTop (𝓝 limitMass) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with T hT
    exact ha.trans_le (limitMass_le hT)
  · obtain ⟨T, hT⟩ := exists_lt_of_ciInf_lt ha
    filter_upwards [eventually_ge_atTop (T : ℝ)] with R hR
    have h0 : (0 : ℝ) < T := one_pos.trans_le T.2
    exact (horizonMass_anti h0 (mem_Ioi.2 (h0.trans_le hR)) hR).trans_lt hT

/-! ### Second moments -/

/-- The second moment grows by the total integral times the elapsed time. -/
theorem heat_second {t : ℝ} (hf : Profile f) (ht : 0 ≤ t) (h : Integrable fun x => x ^ 2 * f x) :
    Integrable (fun x => x ^ 2 * heat t f x) ∧
      ∫ x, x ^ 2 * heat t f x = (∫ x, x ^ 2 * f x) + t * mass f := by
  have i1 : Integrable fun x => x * f x := by
    refine (hf.int.add h).mono' (continuous_id.mul hf.cont).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg x)]
    have : |x| ≤ 1 + x ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x| - 1)]
    have := mul_le_mul_of_nonneg_right this (hf.nonneg x)
    simp only [Pi.add_apply]; linarith
  -- the integral over space after a shift by `u`
  have slice : ∀ u, Integrable (fun x => x ^ 2 * f (x + u)) ∧ ∫ x, x ^ 2 * f (x + u) =
      (∫ x, x ^ 2 * f x) - 2 * u * (∫ x, x * f x) + u ^ 2 * mass f := by
    intro u
    have j1 : Integrable (fun x => x ^ 2 * f x - 2 * u * (x * f x)) := h.sub (i1.const_mul _)
    have j2 : Integrable (fun x => x ^ 2 * f x - 2 * u * (x * f x) + u ^ 2 * f x) :=
      j1.add (hf.int.const_mul _)
    have e : ∀ x, x ^ 2 * f (x + u) = (fun y => y ^ 2 * f y - 2 * u * (y * f y) + u ^ 2 * f y)
        (x + u) := fun x => by simp only; ring
    simp_rw [e]
    refine ⟨j2.comp_add_right u, ?_⟩
    rw [integral_add_right_eq_self
      (fun y => y ^ 2 * f y - 2 * u * (y * f y) + u ^ 2 * f y) u,
      integral_add j1 (hf.int.const_mul _), integral_sub h (i1.const_mul _), integral_const_mul,
      integral_const_mul, mass]
  have hu2 := pow_int t 2
  have hprod : Integrable (Function.uncurry fun x u => x ^ 2 * f (x + u))
      (volume.prod (gauss t)) := by
    have hm : AEStronglyMeasurable (Function.uncurry fun x u => x ^ 2 * f (x + u))
        (volume.prod (gauss t)) :=
      ((continuous_fst.pow 2).mul (hf.cont.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    refine ⟨Eventually.of_forall fun u => (slice u).1, ?_⟩
    have e : ∀ u, ∫ x, ‖Function.uncurry (fun x u => x ^ 2 * f (x + u)) (x, u)‖ =
        (∫ x, x ^ 2 * f x) - 2 * u * (∫ x, x * f x) + u ^ 2 * mass f := fun u => by
      rw [← (slice u).2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.nonneg _))]
    simp_rw [e]
    exact ((integrable_const _).sub (((id_int t).const_mul 2).mul_const _)).add (hu2.mul_const _)
  have e : (fun x => x ^ 2 * heat t f x) = fun x => ∫ u, x ^ 2 * f (x + u) ∂gauss t := by
    funext x; rw [integral_const_mul]; rfl
  rw [e]
  refine ⟨hprod.integral_prod_left, ?_⟩
  rw [integral_integral_swap hprod]
  simp_rw [fun u => (slice u).2]
  have j1 : Integrable (fun u => (∫ x, x ^ 2 * f x) - 2 * u * (∫ x, x * f x)) (gauss t) :=
    (integrable_const _).sub (((id_int t).const_mul 2).mul_const _)
  rw [integral_add j1 (hu2.mul_const _), integral_sub (integrable_const _)
    (((id_int t).const_mul 2).mul_const _), integral_mul_const, integral_mul_const,
    integral_const_mul, moment_one, moment_two' ht]
  simp

lemma second_mono {g : ℝ → ℝ} (hf : Profile f) (h : ∀ x, f x ≤ g x)
    (hg : Integrable fun x => x ^ 2 * g x) :
    Integrable (fun x => x ^ 2 * f x) ∧ ∫ x, x ^ 2 * f x ≤ ∫ x, x ^ 2 * g x := by
  have h1 : ∀ x, x ^ 2 * f x ≤ x ^ 2 * g x := fun x =>
    mul_le_mul_of_nonneg_left (h x) (sq_nonneg x)
  have h2 : Integrable fun x => x ^ 2 * f x := by
    refine hg.mono' ((continuous_pow 2).mul hf.cont).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg x) (hf.nonneg _))]
    exact h1 x
  exact ⟨h2, integral_mono h2 hg h1⟩

lemma second_one (h : IsPrice 1 L) :
    Integrable (fun x => x ^ 2 * answer L x) ∧ ∫ x, x ^ 2 * answer L x ≤ 32 := by
  have hp := answer_profile h
  have hn : ∀ x, 0 ≤ x ^ 2 * answer L x := fun x => mul_nonneg (sq_nonneg x) (hp.nonneg x)
  have h1 : ∫⁻ x, ENNReal.ofReal (x ^ 2 * answer L x) ≤ 32 := by
    refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) cover_bounds.2
    exact mul_le_mul_of_nonneg_left (by simpa using answer_le_cover h x) (sq_nonneg x)
  have hc : Continuous fun x => x ^ 2 * answer L x := (continuous_pow 2).mul hp.cont
  have h2 : Integrable (fun x => x ^ 2 * answer L x) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)]
    exact h1.trans_lt (by simp)
  refine ⟨h2, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num),
    ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall hn)]
  exact h1.trans (by simp)

/-- The second moment at horizon `T`. -/
theorem second_moment (h : IsPrice T L) (hT : 1 ≤ T) :
    Integrable (fun x => x ^ 2 * answer L x) ∧
      ∫ x, x ^ 2 * answer L x ≤ 32 + 8 * (T - 1) := by
  rcases hT.eq_or_lt with rfl | hT
  · have := second_one h
    exact ⟨this.1, by linarith [this.2]⟩
  · obtain ⟨M, N, p, h1, h2, -, h3, h4, -, -, -, h5⟩ := h.cut one_pos hT
    have hp := answer_profile h1
    obtain ⟨a1, a2⟩ := heat_second hp h3.span_nonneg (second_one h1).1
    have hle : ∀ x, answer L x ≤ heat (span N) (answer M) x := by
      rw [h5]; exact evolve_le_heat h3 hp
    obtain ⟨b1, b2⟩ := second_mono (answer_profile h) hle a1
    refine ⟨b1, b2.trans ?_⟩
    rw [a2, h4]
    have h6 := mul_le_mul_of_nonneg_left (mass_one h1) (sub_pos.2 hT).le
    linarith [(second_one h1).2]

/-- The integral beyond distance `H`. -/
lemma tail_le {C H : ℝ} (hf : Profile f) (hH : 0 < H) (h : Integrable fun x => x ^ 2 * f x)
    (hC : ∫ x, x ^ 2 * f x ≤ C) : ∫ x in {x : ℝ | H < |x|}, f x ≤ C / H ^ 2 := by
  have hm : MeasurableSet {x : ℝ | H < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  rw [le_div_iff₀ (by positivity), ← integral_mul_const]
  refine le_trans ?_ hC
  refine le_trans (setIntegral_mono_on (hf.int.mul_const _).integrableOn h.integrableOn hm
    fun x hx => ?_) (setIntegral_le_integral h (Eventually.of_forall fun x =>
      mul_nonneg (sq_nonneg x) (hf.nonneg x)))
  have : H ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hH.le (le_of_lt hx) 2
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right this (hf.nonneg x)

end Band
