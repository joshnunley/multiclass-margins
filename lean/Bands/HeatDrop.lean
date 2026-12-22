import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Prod

/-! The two operations of the recursion for the restricted capacity: averaging over a Gaussian
increment, and the drop at a decrease of the price. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace Band

/-- The law of a Gaussian increment of variance `t`. -/
abbrev gauss (t : ℝ) : Measure ℝ := gaussianReal 0 t.toNNReal

/-- Heat evolution for time `t`, the average over a Gaussian increment of variance `t`. -/
def heat (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, f (x + y) ∂gauss t

/-- The drop of size `d`. For `d > 0` this is the infimum over shifts `z` of `f (x + z) + z ^ 2 / d`,
see `drop_eq`. The form used here also makes sense for `d = 0`, where nothing changes. -/
def drop (d : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ⨅ z : ℝ, f (x + d * z) + d * z ^ 2

/-- The infimum in the form of the paper. -/
theorem drop_eq {d : ℝ} (hd : 0 < d) (f : ℝ → ℝ) (x : ℝ) :
    drop d f x = ⨅ z : ℝ, f (x + z) + z ^ 2 / d := by
  refine (Equiv.mulLeft₀ d hd.ne').iInf_congr fun z => ?_
  simp only [Equiv.mulLeft₀_apply]
  congr 1
  field_simp

/-- Nonnegative, symmetric, decreasing away from zero, Lipschitz and integrable. -/
structure Profile (f : ℝ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  anti : ∀ x y, |x| ≤ |y| → f y ≤ f x
  lip : ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * |x - y|
  int : Integrable f

namespace Profile
variable {f g : ℝ → ℝ}

lemma even (h : Profile f) (x : ℝ) : f (-x) = f x :=
  le_antisymm (h.anti _ _ (by simp)) (h.anti _ _ (by simp))

lemma abs (h : Profile f) (x : ℝ) : f |x| = f x :=
  le_antisymm (h.anti _ _ (by simp)) (h.anti _ _ (by simp))

lemma le_zero (h : Profile f) (x : ℝ) : f x ≤ f 0 := h.anti _ _ (by simp)

lemma cont (h : Profile f) : Continuous f := by
  obtain ⟨K, hK, hl⟩ := h.lip
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact hl x y

lemma bound (h : Profile f) (x : ℝ) : ‖f x‖ ≤ f 0 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]; exact h.le_zero x

lemma shift_int (h : Profile f) (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun y => f (x + y)) μ :=
  Integrable.of_bound (h.cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (f 0) (Eventually.of_forall fun _ => h.bound _)

lemma smul (h : Profile f) {c : ℝ} (hc : 0 ≤ c) : Profile fun x => c * f x where
  nonneg x := mul_nonneg hc (h.nonneg x)
  anti x y hxy := mul_le_mul_of_nonneg_left (h.anti x y hxy) hc
  lip := by
    obtain ⟨K, hK, hl⟩ := h.lip
    refine ⟨c * K, mul_nonneg hc hK, fun x y => ?_⟩
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl x y) hc
  int := h.int.const_mul c

end Profile

section drop
variable {f g : ℝ → ℝ} {d e : ℝ}

lemma drop_bdd (hd : 0 ≤ d) (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    BddBelow (range fun z : ℝ => f (x + d * z) + d * z ^ 2) :=
  ⟨0, by rintro _ ⟨z, rfl⟩; exact add_nonneg (hf _) (mul_nonneg hd (sq_nonneg z))⟩

/-- Any shift bounds the drop from above. -/
lemma drop_le (hd : 0 ≤ d) (hf : ∀ x, 0 ≤ f x) (x z : ℝ) :
    drop d f x ≤ f (x + d * z) + d * z ^ 2 := ciInf_le (drop_bdd hd hf x) z

lemma drop_le_self (hd : 0 ≤ d) (hf : ∀ x, 0 ≤ f x) (x : ℝ) : drop d f x ≤ f x := by
  simpa using drop_le hd hf x 0

lemma le_drop {b x : ℝ} (h : ∀ z, b ≤ f (x + d * z) + d * z ^ 2) : b ≤ drop d f x := le_ciInf h

lemma drop_nonneg (hd : 0 ≤ d) (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ drop d f x :=
  le_drop fun z => add_nonneg (hf _) (mul_nonneg hd (sq_nonneg z))

@[simp] lemma drop_zero (f : ℝ → ℝ) : drop 0 f = f := by
  funext x; simp [drop]

lemma drop_mono (hd : 0 ≤ d) (hf : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) (x : ℝ) :
    drop d f x ≤ drop d g x :=
  le_drop fun z => (drop_le hd hf x z).trans (by linarith [h (x + d * z)])

/-- A one-sided affine comparison passes through a drop. -/
lemma drop_affine {c b : ℝ} (hd : 0 ≤ d) (hc : 1 ≤ c) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, f x ≤ c * g x + b) (x : ℝ) : drop d f x ≤ c * drop d g x + b := by
  have hc0 : 0 < c := by linarith
  have h1 : (drop d f x - b) / c ≤ drop d g x := le_drop fun z => by
    rw [div_le_iff₀ hc0]
    have h2 := drop_le hd hf x z
    have h3 := h (x + d * z)
    have h4 : 0 ≤ (c - 1) * (d * z ^ 2) :=
      mul_nonneg (by linarith) (mul_nonneg hd (sq_nonneg z))
    linarith
  rw [div_le_iff₀ hc0] at h1
  linarith

lemma drop_smul {c : ℝ} (hc : 0 < c) (d : ℝ) (f : ℝ → ℝ) :
    drop (d / c) (fun x => c * f x) = fun x => c * drop d f x := by
  funext x
  rw [drop, drop, Real.mul_iInf_of_nonneg hc.le]
  refine (Equiv.mulLeft₀ c⁻¹ (inv_ne_zero hc.ne')).iInf_congr fun z => ?_
  simp only [Equiv.mulLeft₀_apply]
  have h1 : d * (c⁻¹ * z) = d / c * z := by field_simp
  rw [h1, mul_add]
  congr 1
  field_simp

/-- Two drops in succession are one drop. -/
theorem drop_drop (hd : 0 ≤ d) (he : 0 ≤ e) (hf : ∀ x, 0 ≤ f x) :
    drop e (drop d f) = drop (d + e) f := by
  funext x
  refine le_antisymm (le_drop fun z => ?_) (le_drop fun z => ?_)
  · have h1 := drop_le he (drop_nonneg hd hf) x z
    have h2 := drop_le hd hf (x + e * z) z
    have h3 : x + e * z + d * z = x + (d + e) * z := by ring
    rw [h3] at h2
    linarith
  · rcases hd.eq_or_lt with rfl | hd'
    · rw [zero_add, drop_zero]; exact drop_le he hf x z
    have hs : 0 < d + e := by linarith
    have key : ∀ y, drop (d + e) f x - e * z ^ 2 ≤ f (x + e * z + d * y) + d * y ^ 2 := by
      intro y
      have h1 := drop_le hs.le hf x ((e * z + d * y) / (d + e))
      rw [mul_div_cancel₀ _ hs.ne', ← add_assoc] at h1
      have h2 : (d + e) * ((e * z + d * y) / (d + e)) ^ 2 ≤ e * z ^ 2 + d * y ^ 2 := by
        rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hs.le (mul_nonneg hd he)) (sq_nonneg (z - y))]
      linarith
    linarith [le_drop key]

/-- The drop of a profile is a profile. -/
theorem Profile.drop (h : Profile f) (hd : 0 ≤ d) : Profile (drop d f) where
  nonneg := drop_nonneg hd h.nonneg
  anti x y hxy := by
    refine le_drop fun z => ?_
    obtain ⟨z', h1, h2⟩ : ∃ z' : ℝ, z' ^ 2 = z ^ 2 ∧ |x + d * z| ≤ |y + d * z'| := by
      have hz := mul_nonneg hd (abs_nonneg z)
      have h3 : |x + d * z| ≤ |y| + d * |z| := by
        calc |x + d * z| ≤ |x| + |d * z| := abs_add_le _ _
          _ ≤ |y| + d * |z| := by rw [abs_mul, abs_of_nonneg hd]; linarith
      rcases le_total 0 y with hy | hy
      · refine ⟨|z|, sq_abs z, h3.trans ?_⟩
        rw [abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ y + d * |z|)]
      · refine ⟨-|z|, by rw [neg_sq, sq_abs], h3.trans ?_⟩
        rw [abs_of_nonpos hy, mul_neg, abs_of_nonpos (by linarith : y + -(d * |z|) ≤ 0)]
        linarith
    have h4 := drop_le hd h.nonneg y z'
    rw [h1] at h4
    linarith [h.anti _ _ h2]
  lip := by
    obtain ⟨K, hK, hl⟩ := h.lip
    have key : ∀ x y, Band.drop d f x - Band.drop d f y ≤ K * |x - y| := by
      intro x y
      have : Band.drop d f x - K * |x - y| ≤ Band.drop d f y := le_drop fun z => by
        have h1 := drop_le hd h.nonneg x z
        have h2 := (abs_le.1 (hl (x + d * z) (y + d * z))).2
        have h3 : x + d * z - (y + d * z) = x - y := by ring
        rw [h3] at h2
        linarith
      linarith
    refine ⟨K, hK, fun x y => abs_le.2 ⟨?_, key x y⟩⟩
    have := key y x
    rw [abs_sub_comm] at this
    linarith
  int := by
    have hc : Continuous (Band.drop d f) := by
      obtain ⟨K, hK, hl⟩ := h.lip
      refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x y => ?_).continuous
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
      have key : ∀ x y, Band.drop d f x - Band.drop d f y ≤ K * |x - y| := by
        intro x y
        have : Band.drop d f x - K * |x - y| ≤ Band.drop d f y := le_drop fun z => by
          have h1 := drop_le hd h.nonneg x z
          have h2 := (abs_le.1 (hl (x + d * z) (y + d * z))).2
          have h3 : x + d * z - (y + d * z) = x - y := by ring
          rw [h3] at h2
          linarith
        linarith
      refine abs_le.2 ⟨?_, key x y⟩
      have := key y x
      rw [abs_sub_comm] at this
      linarith
    refine h.int.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (drop_nonneg hd h.nonneg x)]
    exact drop_le_self hd h.nonneg x

end drop

section heat
variable {f g : ℝ → ℝ} {s t : ℝ}

lemma heat_mono (hf : Profile f) (hg : Profile g) (h : ∀ x, f x ≤ g x) (x : ℝ) :
    heat t f x ≤ heat t g x :=
  integral_mono (hf.shift_int _ x) (hg.shift_int _ x) fun y => h (x + y)

lemma heat_affine {c b : ℝ} (hf : Profile f) (hg : Profile g) (h : ∀ x, f x ≤ c * g x + b)
    (x : ℝ) : heat t f x ≤ c * heat t g x + b := by
  have h1 : heat t f x ≤ ∫ y, (c * g (x + y) + b) ∂gauss t :=
    integral_mono (hf.shift_int _ x) (((hg.shift_int _ x).const_mul c).add (integrable_const b))
      fun y => h (x + y)
  rw [integral_add ((hg.shift_int _ x).const_mul c) (integrable_const b), integral_const_mul,
    integral_const] at h1
  simpa [heat] using h1

lemma heat_smul (c : ℝ) (f : ℝ → ℝ) : heat t (fun x => c * f x) = fun x => c * heat t f x := by
  funext x; exact integral_const_mul _ _

@[simp] lemma heat_zero (f : ℝ → ℝ) : heat 0 f = f := by
  funext x
  rw [heat, gauss, Real.toNNReal_zero, gaussianReal_zero_var, integral_dirac, add_zero]

/-- Successive heat evolutions. -/
theorem heat_heat (hf : Profile f) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    heat s (heat t f) = heat (s + t) f := by
  funext x
  have h1 : gauss (s + t) = gauss s ∗ gauss t := by
    rw [gaussianReal_conv_gaussianReal, add_zero, ← Real.toNNReal_add hs ht]
  have h2 : Integrable (fun y => f (x + y)) (gauss s ∗ gauss t) := by
    rw [← h1]; exact hf.shift_int _ x
  rw [heat, heat, h1, integral_conv h2]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [heat, add_assoc]

/-- A drop before an average gives a smaller value than a drop after it. -/
theorem heat_drop_le {d : ℝ} (hf : Profile f) (hd : 0 ≤ d) (x : ℝ) :
    heat t (drop d f) x ≤ drop d (heat t f) x := by
  refine le_drop fun z => ?_
  have h1 : heat t (drop d f) x ≤ ∫ y, (f (x + d * z + y) + d * z ^ 2) ∂gauss t := by
    refine integral_mono ((hf.drop hd).shift_int _ x)
      ((hf.shift_int _ _).add (integrable_const _)) fun y => ?_
    have := drop_le hd hf.nonneg (x + y) z
    have e : x + y + d * z = x + d * z + y := by ring
    rwa [e] at this
  rw [integral_add (hf.shift_int _ _) (integrable_const _), integral_const] at h1
  simpa [heat] using h1

end heat

end Band
