import Bands.GaussFacts
import Bands.PriceOrder

/-! An upper bound for the recursion which holds for every price, and its consequences for the
total integral and the second moment. The bound comes from a displacement that is planned with the
Gaussian increments still to come: `gap` is its mean and `part` the mass that pays for its
variance. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace Band

/-- Expected distance that is missing to reach the point one, `E (1 - y - G)₊`. -/
def gap (s y : ℝ) : ℝ := ∫ u, max (1 - y - u) 0 ∂gauss s

/-- The probability `P (y + G < 1)`. -/
def part (s y : ℝ) : ℝ := (gauss s).real (Iio (1 - y))

variable {s t : ℝ}

lemma part_nonneg (s y : ℝ) : 0 ≤ part s y := measureReal_nonneg
lemma part_le_one (s y : ℝ) : part s y ≤ 1 := measureReal_le_one
lemma gap_nonneg (s y : ℝ) : 0 ≤ gap s y := integral_nonneg fun _ => le_max_right _ _

lemma gap_zero (y : ℝ) : gap 0 y = max (1 - y) 0 := by
  rw [gap, gauss, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac, sub_zero]

lemma id_int (t : ℝ) : Integrable (fun x : ℝ => x) (gauss t) := by
  simpa using pow_int t 1

lemma pos_int (t a : ℝ) : Integrable (fun u => max (a - u) 0) (gauss t) :=
  ((integrable_const a).sub (id_int t)).pos_part

lemma gap_diff {s x y : ℝ} (h : x ≤ y) : 0 ≤ gap s x - gap s y ∧ gap s x - gap s y ≤ y - x := by
  rw [gap, gap, ← integral_sub (pos_int s _) (pos_int s _)]
  have h1 : ∀ u, 0 ≤ max (1 - x - u) 0 - max (1 - y - u) 0 ∧
      max (1 - x - u) 0 - max (1 - y - u) 0 ≤ y - x := by
    intro u
    constructor
    · exact sub_nonneg.2 (max_le_max_right _ (by linarith))
    · rw [sub_le_iff_le_add]
      refine max_le ?_ (by linarith [le_max_right (1 - y - u) 0])
      linarith [le_max_left (1 - y - u) 0]
  refine ⟨integral_nonneg fun u => (h1 u).1, ?_⟩
  have := integral_mono ((pos_int s (1 - x)).sub (pos_int s (1 - y)))
    (integrable_const (μ := gauss s) (y - x)) (fun u => (h1 u).2)
  simpa using this

lemma gap_cont (s : ℝ) : Continuous (gap s) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  rcases le_total x y with h | h
  · have := gap_diff (s := s) h
    rw [abs_of_nonneg this.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact this.2
  · have := gap_diff (s := s) h
    rw [abs_sub_comm, abs_of_nonneg this.1, abs_of_nonneg (sub_nonneg.2 h)]; exact this.2

lemma gap_growth (s x : ℝ) : |gap s x| ≤ gap s 0 + 1 * |x| := by
  rw [abs_of_nonneg (gap_nonneg s x), one_mul]
  rcases le_total x 0 with h | h
  · have := (gap_diff (s := s) h).2
    rw [abs_of_nonpos h]; linarith
  · have := (gap_diff (s := s) h).1
    rw [abs_of_nonneg h]; linarith

lemma gauss_add (hs : 0 ≤ s) (ht : 0 ≤ t) : gauss (t + s) = gauss t ∗ gauss s := by
  rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add ht hs]

/-- The mean of `gap` over a further increment. -/
lemma gap_heat (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ∫ u, gap s (y + u) ∂gauss t = gap (s + t) y := by
  have h1 : Integrable (fun u => max (1 - y - u) 0) (gauss t ∗ gauss s) := by
    rw [← gauss_add hs ht]; exact pos_int _ _
  rw [gap, add_comm, gauss_add hs ht, integral_conv h1]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  congr 1; ring

lemma part_heat (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ∫ u, part s (y + u) ∂gauss t = part (s + t) y := by
  have h1 : Integrable ((Iio (1 - y)).indicator fun _ => (1 : ℝ)) (gauss t ∗ gauss s) :=
    (integrable_const _).indicator measurableSet_Iio
  have h2 : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a : ℝ),
      μ.real (Iio a) = ∫ x, (Iio a).indicator (fun _ => (1 : ℝ)) x ∂μ := fun μ _ a => by
    rw [integral_indicator_const _ measurableSet_Iio]; simp
  rw [part, add_comm, h2, gauss_add hs ht, integral_conv h1]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [part]
  rw [h2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [indicator, mem_Iio]
  congr 1
  refine propext ⟨fun h => by linarith, fun h => by linarith⟩

lemma part_int (s t y : ℝ) : Integrable (fun u => part s (y + u)) (gauss t) := by
  have h : Antitone fun u => part s (y + u) := fun a b hab =>
    measureReal_mono (Iio_subset_Iio (by linarith))
  exact Integrable.of_bound h.measurable.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
    rw [Real.norm_eq_abs, abs_of_nonneg (part_nonneg _ _)]; exact part_le_one _ _)

lemma gap_growth' (s y x : ℝ) : |gap s (y + x)| ≤ (gap s 0 + |y|) + 1 * |x| := by
  have := gap_growth s (y + x)
  have := abs_add_le y x
  linarith

lemma gap_shift_int (s t y : ℝ) : Integrable (fun u => gap s (y + u)) (gauss t) := by
  simpa using pow_mul_int t 0 ((gap_cont s).comp (continuous_const.add continuous_id))
    (gap_growth' s y)

lemma gap_sq_int (s t y : ℝ) : Integrable (fun u => gap s (y + u) ^ 2) (gauss t) := by
  have h : ∀ x, |gap s (y + x) ^ 2| ≤ 2 * (gap s 0 + |y|) ^ 2 + 2 * x ^ 2 := by
    intro x
    have h1 := gap_growth' s y x
    have h2 := gap_nonneg s 0
    rw [abs_pow]
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    nlinarith [sq_nonneg (gap s 0 + |y| - |x|), sq_abs x]
  refine ((integrable_const _).add ((pow_int t 2).const_mul 2)).mono'
    (((gap_cont s).comp (continuous_const.add continuous_id)).pow 2).aestronglyMeasurable
    (Eventually.of_forall h)

/-- The second moment after a further increment. The extra variance is paid by `part`. -/
theorem gap_sq_heat (hs : 0 ≤ s) (ht : 0 ≤ t) (y : ℝ) :
    ∫ u, gap s (y + u) ^ 2 ∂gauss t ≤ gap (s + t) y ^ 2 + t * part (s + t) y := by
  have hc : Continuous fun u => gap s (y + u) := (gap_cont s).comp (by fun_prop)
  have i4 : Integrable (fun x => x * gap s (y + x)) (gauss t) := by
    simpa using pow_mul_int t 1 hc (gap_growth' s y)
  have h1 := variance_le hc (fun x z h => ?_) (gap_shift_int s t y) (gap_sq_int s t y) (id_int t)
    i4 (moment_one t)
  swap
  · have := gap_diff (s := s) (show y + x ≤ y + z by linarith)
    exact ⟨this.1, this.2.trans (by linarith)⟩
  rw [gap_heat hs ht] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  -- exchange the two increments and integrate by parts in the first one
  have i5 : Integrable (Function.uncurry fun x u => -x * max (1 - (y + x) - u) 0)
      ((gauss t).prod (gauss s)) := by
    have j1 : Integrable (fun z : ℝ × ℝ => |z.1| * (|1 - y| + |z.1| + |z.2|))
        ((gauss t).prod (gauss s)) := by
      have k1 := ((id_int t).abs.const_mul |1 - y|).comp_fst (gauss s)
      have k2 := (pow_int t 2).comp_fst (gauss s)
      have k3 := (id_int t).abs.mul_prod (id_int s).abs
      refine ((k1.add k2).add k3).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply]
      rw [← sq_abs z.1]; ring
    refine j1.mono' (Continuous.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have a1 := le_abs_self (1 - y)
    have a2 := neg_abs_le z.1
    have a3 := neg_abs_le z.2
    linarith
  have h2 : ∫ x, -x * gap s (y + x) ∂gauss t =
      ∫ x, ∫ u, -x * max (1 - (y + x) - u) 0 ∂gauss s ∂gauss t := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [gap]
    rw [integral_const_mul]
  rw [h2, integral_integral_swap i5]
  have h3 : ∀ u, ∫ x, -x * max (1 - (y + x) - u) 0 ∂gauss t = t * part t (y + u) := by
    intro u
    rw [part, ← stein_gap ht]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    congr 2; ring
  simp_rw [h3]
  rw [integral_const_mul, part_heat ht hs, add_comm t s]

/-- Bound for a profile when the elapsed time is `s`, the price is `p` and the integral of the
price so far is at most `I`. The number `c` is a shift that has already been made. -/
def Enveloped (s p I : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ b c, f (b + c) ≤ p * (gap s b - c) ^ 2 + I * part s b

lemma enveloped_base {p : ℝ} (hp : 0 ≤ p) : Enveloped 0 p 0 (base p 1) := by
  intro b c
  rw [zero_mul, add_zero, gap_zero, base]
  refine mul_le_mul_of_nonneg_left ?_ hp
  have h1 : 1 - b ≤ max (1 - b) 0 := le_max_left _ _
  rcases le_total (1 - |b + c|) 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg (max (1 - b) 0 - c)]
  · rw [max_eq_left h]
    have h2 := le_abs_self (b + c)
    exact pow_le_pow_left₀ h (by linarith) 2

variable {f : ℝ → ℝ} {p I : ℝ}

lemma Enveloped.heat (h : Enveloped s p I f) (hf : Profile f) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (ht : 0 ≤ t) : Enveloped (s + t) p (I + t * p) (heat t f) := by
  intro b c
  have i1 : Integrable (fun u => p * (gap s (b + u) ^ 2 - 2 * c * gap s (b + u) + c ^ 2))
      (gauss t) := (((gap_sq_int s t b).sub ((gap_shift_int s t b).const_mul (2 * c))).add
    (integrable_const (c ^ 2))).const_mul p
  have i2 := (part_int s t b).const_mul I
  have h1 : Band.heat t f (b + c) ≤ ∫ u, (p * (gap s (b + u) ^ 2 - 2 * c * gap s (b + u) + c ^ 2) +
      I * part s (b + u)) ∂gauss t := by
    refine integral_mono (hf.shift_int _ _) (i1.add i2) fun u => ?_
    have := h (b + u) c
    have e : b + u + c = b + c + u := by ring
    rw [e] at this
    refine this.trans (le_of_eq ?_)
    ring
  have h2 := gap_sq_heat hs ht b
  have i3 : Integrable (fun u => gap s (b + u) ^ 2 - 2 * c * gap s (b + u)) (gauss t) :=
    (gap_sq_int s t b).sub ((gap_shift_int s t b).const_mul (2 * c))
  rw [integral_add i1 i2, integral_const_mul, integral_add i3 (integrable_const _),
    integral_sub (gap_sq_int s t b) ((gap_shift_int s t b).const_mul (2 * c)),
    integral_const_mul, integral_const_mul, gap_heat hs ht, part_heat hs ht] at h1
  simp only [integral_const, probReal_univ, one_smul] at h1
  have h3 := mul_le_mul_of_nonneg_left h2 hp
  refine h1.trans ?_
  nlinarith

lemma Enveloped.drop {q : ℝ} (h : Enveloped s p I f) (hf : ∀ x, 0 ≤ f x) (hq : 0 < q)
    (hqp : q ≤ p) : Enveloped s q I (drop (1 / q - 1 / p) f) := by
  intro b c
  have hp : 0 < p := hq.trans_le hqp
  have h1 := drop_le (drop_size hq hqp) hf (b + c) (q * (gap s b - c))
  have h2 := h b (c + (1 / q - 1 / p) * (q * (gap s b - c)))
  rw [← add_assoc] at h2
  refine (h1.trans (add_le_add_left h2 _)).trans (le_of_eq ?_)
  field_simp
  ring

/-- The bound is carried through all stages of a price. -/
theorem Enveloped.evolve {L : List (ℝ × ℝ)} (h : Enveloped s p I f) (hL : Steps p L)
    (hf : Profile f) (hs : 0 ≤ s) :
    Enveloped (s + span L) (last p L) (I + budget L) (evolve L p f) := by
  induction L generalizing s p I f with
  | nil => simpa [last, Band.evolve] using h
  | cons a L ih =>
    obtain ⟨h1, h2, h3, h4⟩ := hL
    have hd := drop_size h2 h3
    have := ih ((h.drop hf.nonneg h2 h3).heat (hf.drop hd) h2.le hs h1.le) h4
      ((hf.drop hd).heat h1.le) (add_nonneg hs h1.le)
    rw [span_cons, budget_cons, ← add_assoc, ← add_assoc]
    exact this

theorem enveloped_answer {T : ℝ} {L : List (ℝ × ℝ)} (h : IsPrice T L) :
    ∃ t p M, L = (t, p) :: M ∧ Enveloped T (last p M) (budget L) (answer L) := by
  obtain ⟨t, p, M, rfl, ht, hp, hM, hT, -⟩ := h.cases
  refine ⟨t, p, M, rfl, ?_⟩
  have h1 := (enveloped_base hp.le).heat (base_profile hp.le zero_le_one) hp.le le_rfl ht.le
  have h2 := h1.evolve hM ((base_profile hp.le zero_le_one).heat ht.le) (by linarith)
  simp only [zero_add] at h2
  rw [hT] at h2
  rw [budget_cons]
  exact h2

/-- The explicit envelope `E (1 - |x| - G)₊ ^ 2 + P (G < 1 - |x|)` for `G` of variance `T`. -/
def cover (T x : ℝ) : ℝ := ∫ u, max (1 - |x| - u) 0 ^ 2 ∂gauss T + part T |x|

lemma cover_nonneg (T x : ℝ) : 0 ≤ cover T x :=
  add_nonneg (integral_nonneg fun _ => sq_nonneg _) (part_nonneg _ _)

lemma pos_sq_int (t a : ℝ) : Integrable (fun u => max (a - u) 0 ^ 2) (gauss t) := by
  have h : ∀ x : ℝ, |max (a - x) 0 ^ 2| ≤ 2 * a ^ 2 + 2 * x ^ 2 := by
    intro x
    rw [abs_of_nonneg (sq_nonneg _)]
    have h1 : max (a - x) 0 ^ 2 ≤ (a - x) ^ 2 := by
      rcases le_total (a - x) 0 with h | h
      · rw [max_eq_right h, zero_pow two_ne_zero]; exact sq_nonneg _
      · rw [max_eq_left h]
    nlinarith [sq_nonneg (a + x)]
  exact ((integrable_const _).add ((pow_int t 2).const_mul 2)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall h)

lemma gap_sq_le (s y : ℝ) : gap s y ^ 2 ≤ ∫ u, max (1 - y - u) 0 ^ 2 ∂gauss s := by
  have i1 := pos_int s (1 - y)
  have i2 := pos_sq_int s (1 - y)
  have h : 0 ≤ ∫ u, (max (1 - y - u) 0 - gap s y) ^ 2 ∂gauss s :=
    integral_nonneg fun _ => sq_nonneg _
  have e : ∀ u, (max (1 - y - u) 0 - gap s y) ^ 2 =
      max (1 - y - u) 0 ^ 2 - 2 * gap s y * max (1 - y - u) 0 + gap s y ^ 2 := fun u => by ring
  simp_rw [e] at h
  have i3 : Integrable (fun u => max (1 - y - u) 0 ^ 2 - 2 * gap s y * max (1 - y - u) 0)
    (gauss s) := i2.sub (i1.const_mul _)
  rw [integral_add i3 (integrable_const _),
    integral_sub i2 (i1.const_mul _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 0 ≤ _ - 2 * gap s y * gap s y + _ at h
  linarith

/-- The profile of every price is below a multiple of the envelope. -/
theorem answer_le_cover {T : ℝ} {L : List (ℝ × ℝ)} (h : IsPrice T L) (x : ℝ) :
    answer L x ≤ max 1 (1 / T) * cover T x := by
  obtain ⟨t, p, M, rfl, he⟩ := enveloped_answer h
  obtain ⟨t', p', M', e, ht, hp, hM, hT, hB⟩ := h.cases
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (t = t' ∧ p = p') ∧ M = M' := by simpa using e
  have hT0 : 0 < T := by rw [← hT]; linarith [hM.span_nonneg]
  have h1 := he |x| 0
  rw [add_zero, sub_zero, (answer_profile h).abs] at h1
  have h2 := hM.budget_ge
  have h3 : last p M ≤ 1 / T := by
    have h4 := mul_le_mul_of_nonneg_left hM.last_le ht.le
    have h5 : last p M * (t + span M) ≤ t * p + budget M := by linarith
    rw [hT] at h5
    rw [le_div_iff₀ hT0]
    exact h5.trans hB
  have h4 := h.budget_le
  calc answer ((t, p) :: M) x ≤ _ := h1
    _ ≤ max 1 (1 / T) * gap T |x| ^ 2 + max 1 (1 / T) * part T |x| := by
        gcongr
        · exact h3.trans (le_max_right _ _)
        · exact part_nonneg _ _
        · exact h4.trans (le_max_left _ _)
    _ ≤ max 1 (1 / T) * cover T x := by
        rw [cover, mul_add]
        exact add_le_add_left (mul_le_mul_of_nonneg_left (gap_sq_le T |x|)
          (zero_le_one.trans (le_max_left _ _))) _

end Band
