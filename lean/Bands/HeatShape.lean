import Bands.HeatDrop
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Heat evolution keeps the shape and the total integral of a profile, and flattens it.
A drop loses at most the height times the longest useful shift. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal
namespace Band

/-- The total integral of a profile. -/
def mass (f : ℝ → ℝ) : ℝ := ∫ x, f x

variable {f g : ℝ → ℝ} {s t d : ℝ}

/-- The density of a Gaussian increment of variance `t`. -/
def dens (t x : ℝ) : ℝ := (√(2 * Real.pi * t))⁻¹ * Real.exp (-x ^ 2 / (2 * t))

lemma dens_eq (ht : 0 < t) (x : ℝ) : gaussianPDFReal 0 t.toNNReal x = dens t x := by
  simp only [gaussianPDFReal_def, dens, Real.coe_toNNReal t ht.le, sub_zero]

lemma dens_nonneg (t x : ℝ) : 0 ≤ dens t x := by unfold dens; positivity

lemma dens_neg (t x : ℝ) : dens t (-x) = dens t x := by simp [dens]

lemma dens_anti (ht : 0 < t) {x y : ℝ} (h : |x| ≤ |y|) : dens t y ≤ dens t x := by
  unfold dens
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have := sq_le_sq.2 h
  rw [neg_div, neg_div, neg_le_neg_iff]
  gcongr

lemma dens_le (ht : 0 < t) (x : ℝ) : dens t x ≤ (√(2 * Real.pi * t))⁻¹ := by
  unfold dens
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
  rw [neg_div]
  exact neg_nonpos.2 (by positivity)

lemma dens_cont (t : ℝ) : Continuous (dens t) := by unfold dens; fun_prop

lemma dens_int (ht : 0 < t) : Integrable (dens t) := by
  have h := integrable_gaussianPDFReal 0 t.toNNReal
  rwa [show gaussianPDFReal 0 t.toNNReal = dens t from funext (dens_eq ht)] at h

lemma dens_total (ht : 0 < t) : ∫ x, dens t x = 1 := by
  have h := integral_gaussianPDFReal_eq_one 0 (v := t.toNNReal) (by simpa using ht)
  rwa [show gaussianPDFReal 0 t.toNNReal = dens t from funext (dens_eq ht)] at h

lemma integral_gauss (ht : 0 < t) (f : ℝ → ℝ) : ∫ y, f y ∂gauss t = ∫ y, dens t y * f y := by
  rw [gauss, integral_gaussianReal_eq_integral_smul (by simpa using ht)]
  simp only [dens_eq ht, smul_eq_mul]

lemma integral_gauss_neg (t : ℝ) (f : ℝ → ℝ) : ∫ y, f (-y) ∂gauss t = ∫ y, f y ∂gauss t := by
  have h := gaussianReal_map_neg (μ := 0) (v := t.toNNReal)
  rw [neg_zero] at h
  conv_rhs => rw [gauss, ← h]
  exact ((MeasurableEquiv.neg ℝ).measurableEmbedding.integral_map _).symm

/-- Heat evolution as an integral against a translated density. -/
lemma heat_dens (ht : 0 < t) (f : ℝ → ℝ) (x : ℝ) : heat t f x = ∫ u, dens t (u - x) * f u := by
  rw [heat, integral_gauss ht,
    ← integral_add_right_eq_self (fun u => dens t (u - x) * f u) x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [add_sub_cancel_right, add_comm x y]

lemma Profile.dens_mul (hf : Profile f) (ht : 0 < t) (x : ℝ) :
    Integrable fun u => dens t (u - x) * f u := by
  refine ((dens_int ht).comp_sub_right x).mul_bdd (c := f 0) hf.cont.aestronglyMeasurable
    (Eventually.of_forall hf.bound)

/-- Heat evolution is at most the total integral times the largest density. -/
theorem heat_le (hf : Profile f) (ht : 0 < t) (x : ℝ) :
    heat t f x ≤ mass f * (√(2 * Real.pi * t))⁻¹ := by
  rw [heat_dens ht, mass, ← integral_mul_const]
  refine integral_mono (hf.dens_mul ht x) (hf.int.mul_const _) fun u => ?_
  simp only
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (dens_le ht _) (hf.nonneg u)

lemma heat_nonneg (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ heat t f x :=
  integral_nonneg fun _ => hf _

lemma heat_even (hf : Profile f) (x : ℝ) : heat t f (-x) = heat t f x := by
  rw [heat, ← integral_gauss_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [← hf.even]; congr 1; ring

private lemma heat_anti_pos (hf : Profile f) (ht : 0 < t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    heat t f y ≤ heat t f x := by
  set k : ℝ → ℝ := fun u => (dens t (u - x) - dens t (u - y)) * f u with hk
  have hi : Integrable k := by
    refine ((hf.dens_mul ht x).sub (hf.dens_mul ht y)).congr (Eventually.of_forall fun u => ?_)
    simp only [hk, Pi.sub_apply]; ring
  have h1 : heat t f x - heat t f y = ∫ u, k u := by
    rw [heat_dens ht, heat_dens ht, ← integral_sub (hf.dens_mul ht x) (hf.dens_mul ht y)]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [hk]; ring
  have h2 : ∫ u, k (x + y - u) = ∫ u, k u := integral_sub_left_eq_self k volume (x + y)
  have h3 : 0 ≤ ∫ u, (k u + k (x + y - u)) := by
    refine integral_nonneg fun u => ?_
    have e1 : dens t (x + y - u - x) = dens t (u - y) := by rw [← dens_neg]; congr 1; ring
    have e2 : dens t (x + y - u - y) = dens t (u - x) := by rw [← dens_neg]; congr 1; ring
    have e : k u + k (x + y - u) =
        (dens t (u - x) - dens t (u - y)) * (f u - f (x + y - u)) := by
      simp only [hk, e1, e2]; ring
    simp only [Pi.zero_apply]
    rw [e]
    rcases le_total (2 * u) (x + y) with h | h
    · refine mul_nonneg (sub_nonneg.2 (dens_anti ht ?_)) (sub_nonneg.2 (hf.anti _ _ ?_))
      · rw [← sq_le_sq]; nlinarith
      · rw [← sq_le_sq]; nlinarith
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (dens_anti ht ?_))
        (sub_nonpos.2 (hf.anti _ _ ?_))
      · rw [← sq_le_sq]; nlinarith
      · rw [← sq_le_sq]; nlinarith
  rw [integral_add hi (hi.comp_sub_left _), h2] at h3
  linarith

lemma dens_slope (ht : 0 < t) (x y : ℝ) : |dens t x - dens t y| ≤ (4 * t)⁻¹ * |x - y| := by
  have hd : ∀ u, HasDerivAt (dens t) (-(u / t) * dens t u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * t)) (-(u / t)) u := by
      have := ((hasDerivAt_pow 2 u).neg).div_const (2 * t)
      convert! this using 1
      field_simp
      norm_num [mul_comm]
    have h2 := (h1.exp).const_mul (√(2 * Real.pi * t))⁻¹
    convert! h2 using 1
    unfold dens; ring
  have hb : ∀ u, |-(u / t) * dens t u| ≤ (4 * t)⁻¹ := by
    intro u
    have h1 : 0 < √(2 * Real.pi * t) := by positivity
    -- `|u| exp (-u²/(2t)) ≤ √t exp (-1/2)`
    have h2 : u ^ 2 / t * Real.exp (-(u ^ 2 / t)) ≤ Real.exp (-1) := by
      have := Real.add_one_le_exp (u ^ 2 / t - 1)
      calc u ^ 2 / t * Real.exp (-(u ^ 2 / t))
          ≤ Real.exp (u ^ 2 / t - 1) * Real.exp (-(u ^ 2 / t)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
    have h3 : (-(u / t) * dens t u) ^ 2 =
        (2 * Real.pi * t ^ 2)⁻¹ * (u ^ 2 / t * Real.exp (-(u ^ 2 / t))) := by
      unfold dens
      have e1 : Real.exp (-u ^ 2 / (2 * t)) ^ 2 = Real.exp (-(u ^ 2 / t)) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp; norm_num [mul_comm]
      have e2 : (√(2 * Real.pi * t))⁻¹ ^ 2 = (2 * Real.pi * t)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (by positivity)]
      rw [mul_pow, mul_pow, e1, e2]
      field_simp
    have h4 : Real.exp (-1) ≤ 0.37 := by
      have := Real.exp_neg_one_lt_d9
      linarith
    have h5 : (2 * Real.pi * t ^ 2)⁻¹ * (u ^ 2 / t * Real.exp (-(u ^ 2 / t))) ≤
        ((4 * t)⁻¹) ^ 2 := by
      calc _ ≤ (2 * Real.pi * t ^ 2)⁻¹ * 0.37 :=
            mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
        _ ≤ (6.28 * t ^ 2)⁻¹ * 0.37 := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            refine inv_anti₀ (by positivity) ?_
            have := Real.pi_gt_d2
            nlinarith [sq_pos_of_pos ht]
        _ ≤ _ := by
            rw [← sub_nonneg]
            have : ((4 * t)⁻¹) ^ 2 - (6.28 * t ^ 2)⁻¹ * 0.37 = (1 / 16 - 0.37 / 6.28) * (t⁻¹) ^ 2 := by
              field_simp
              ring
            rw [this]
            exact mul_nonneg (by norm_num) (sq_nonneg _)
    rw [← h3] at h5
    exact abs_le_of_sq_le_sq h5 (by positivity)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ)
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => by rw [Real.norm_eq_abs]; exact hb u)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- After time `t` the slope is at most a quarter of the total integral over `t`. -/
theorem heat_slope (hf : Profile f) (ht : 0 < t) (x y : ℝ) :
    |heat t f x - heat t f y| ≤ mass f * (4 * t)⁻¹ * |x - y| := by
  rw [heat_dens ht, heat_dens ht, ← integral_sub (hf.dens_mul ht x) (hf.dens_mul ht y),
    mass, mul_assoc, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans ?_
  refine integral_mono ((hf.dens_mul ht x).sub (hf.dens_mul ht y)).abs (hf.int.mul_const _)
    fun u => ?_
  simp only
  rw [← sub_mul, abs_mul, abs_of_nonneg (hf.nonneg u), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hf.nonneg u)
  have := dens_slope ht (u - x) (u - y)
  have e : u - x - (u - y) = -(x - y) := by ring
  rwa [e, abs_neg] at this

private lemma prod_int (hf : Profile f) (t : ℝ) :
    Integrable (Function.uncurry fun x y => f (x + y)) (volume.prod (gauss t)) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y => f (x + y))
      (volume.prod (gauss t)) :=
    (hf.cont.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨Eventually.of_forall fun y => hf.int.comp_add_right y, ?_⟩
  have : ∀ y, ∫ x, ‖Function.uncurry (fun x y => f (x + y)) (x, y)‖ = ∫ x, ‖f x‖ := fun y =>
    integral_add_right_eq_self (fun x => ‖f x‖) y
  simp_rw [this]
  exact integrable_const _

lemma heat_int (hf : Profile f) : Integrable (heat t f) := (prod_int hf t).integral_prod_left

/-- Heat evolution keeps the total integral. -/
theorem heat_mass (hf : Profile f) (t : ℝ) : mass (heat t f) = mass f := by
  unfold mass heat
  rw [integral_integral_swap (prod_int hf t)]
  have : ∀ y, ∫ x, f (x + y) = ∫ x, f x := fun y => integral_add_right_eq_self f y
  simp_rw [this]
  simp

/-- The heat evolution of a profile is a profile. -/
theorem Profile.heat (hf : Profile f) (ht : 0 ≤ t) : Profile (heat t f) := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [heat_zero]
  refine ⟨heat_nonneg hf.nonneg, fun x y h => ?_, ?_, heat_int hf⟩
  · have e : ∀ x, Band.heat t f |x| = Band.heat t f x := fun x => by
      rcases abs_choice x with h | h <;> rw [h]
      exact heat_even hf x
    rw [← e x, ← e y]
    exact heat_anti_pos hf ht (abs_nonneg x) h
  · refine ⟨mass f * (4 * t)⁻¹, mul_nonneg (integral_nonneg hf.nonneg) (by positivity), ?_⟩
    exact heat_slope hf ht

lemma mass_nonneg (hf : Profile f) : 0 ≤ mass f := integral_nonneg hf.nonneg

lemma mass_mono (hf : Profile f) (hg : Profile g) (h : ∀ x, f x ≤ g x) : mass f ≤ mass g :=
  integral_mono hf.int hg.int h

lemma mass_half (hf : Profile f) : mass f = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have h := integral_comp_abs (f := f)
  simp_rw [hf.abs] at h
  exact h

/-- A shift of length `b` bounds the loss. No differentiability is assumed. -/
theorem translate_loss {H b : ℝ} (hb : 0 ≤ b) (hf : Profile f) (hg : Profile g)
    (hH : ∀ x, f x ≤ H) (hl : ∀ x, 0 ≤ x → f (x + b) ≤ g x) : mass f - mass g ≤ 2 * H * b := by
  have hstart : (∫ x in (0:ℝ)..b, f x) ≤ b * H := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hb
      (hf.cont.intervalIntegrable 0 b) (intervalIntegrable_const (c := H)) (fun x _ => hH x)
    simpa using hh
  have h (r : ℝ) (hr : 0 ≤ r) :
      (∫ x in (0:ℝ)..r+b, f x) - (∫ x in (0:ℝ)..r, g x) ≤ b*H := by
    have hh := intervalIntegral.integral_mono_on (μ := volume) hr
      ((hf.cont.comp (continuous_id.add (continuous_const (y := b)))).intervalIntegrable 0 r)
      (hg.cont.intervalIntegrable 0 r) (fun x hx => hl x hx.1)
    change (∫ x in (0:ℝ)..r, f (x+b)) ≤ _ at hh
    rw [intervalIntegral.integral_comp_add_right,zero_add] at hh
    have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hf.cont.intervalIntegrable 0 b) (hf.cont.intervalIntegrable b (r+b))
    linarith
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 hf.int.integrableOn
    (show Tendsto (fun r : ℝ => r + b) atTop atTop from tendsto_atTop_add_const_right _ _ tendsto_id)
  have t2 := intervalIntegral_tendsto_integral_Ioi 0 hg.int.integrableOn
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have he := le_of_tendsto (t1.sub t2) (eventually_atTop.2 ⟨0,h⟩)
  rw [mass_half hf, mass_half hg]
  linarith

/-- Loss of a drop for a profile of height `H` and slope `L`. -/
theorem drop_loss {H L : ℝ} (hd : 0 ≤ d) (hL : 0 ≤ L) (hf : Profile f) (hH : ∀ x, f x ≤ H)
    (hl : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    mass f - mass (drop d f) ≤ 2 * H * (d * L) := by
  refine translate_loss (mul_nonneg hd hL) hf (hf.drop hd) hH fun x hx => le_drop fun z => ?_
  have hdL := mul_nonneg hd hL
  rcases le_or_gt |z| L with h | h
  · have h1 : |x + d * z| ≤ |x + d * L| := by
      rw [abs_of_nonneg (add_nonneg hx hdL)]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg hx, abs_mul, abs_of_nonneg hd]
      have := mul_le_mul_of_nonneg_left h hd
      linarith
    exact (hf.anti _ _ h1).trans (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg z)))
  · have h1 := (abs_le.1 (hl x (x + d * z))).2
    have h2 : |x - (x + d * z)| = d * |z| := by
      rw [sub_add_cancel_left, abs_neg, abs_mul, abs_of_nonneg hd]
    rw [h2] at h1
    have h3 : f (x + d * L) ≤ f x := hf.anti _ _ (by
      rw [abs_of_nonneg hx, abs_of_nonneg (add_nonneg hx hdL)]; linarith)
    have h4 : L * (d * |z|) ≤ d * z ^ 2 := by
      rw [← sq_abs z]
      nlinarith [mul_nonneg (mul_nonneg hd (abs_nonneg z)) (sub_nonneg.2 h.le)]
    linarith

/-- Loss of a drop in terms of the height only. -/
theorem drop_height_loss {H : ℝ} (hd : 0 ≤ d) (hf : Profile f) (hH : ∀ x, f x ≤ H) :
    mass f - mass (drop d f) ≤ 2 * H * √(d * H) := by
  have hH0 : 0 ≤ H := (hf.nonneg 0).trans (hH 0)
  refine translate_loss (Real.sqrt_nonneg _) hf (hf.drop hd) hH fun x hx => le_drop fun z => ?_
  have hs := Real.sqrt_nonneg (d * H)
  rcases le_or_gt (|d * z|) √(d * H) with h | h
  · refine (hf.anti _ _ ?_).trans (le_add_of_nonneg_right (mul_nonneg hd (sq_nonneg z)))
    rw [abs_of_nonneg (add_nonneg hx hs)]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx]; linarith
  · have h1 := (Real.sqrt_lt' (hs.trans_lt h)).1 h
    rw [sq_abs, mul_pow] at h1
    have h2 : H ≤ d * z ^ 2 := by
      rcases hd.eq_or_lt with rfl | hd'
      · simp at h1
      · nlinarith
    exact (hH _).trans (h2.trans (le_add_of_nonneg_left (hf.nonneg _)))

lemma drop_mass_le (hd : 0 ≤ d) (hf : Profile f) : mass (drop d f) ≤ mass f :=
  mass_mono (hf.drop hd) hf (drop_le_self hd hf.nonneg)

end Band
