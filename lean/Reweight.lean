import Tilt
import Facing
import Spread
/-! Weights that vanish off the rows a frame fits, have mean one and have no first moments. Their correlation under two
frames is of second order when the frames have a small overlap, and is a sum over pairs of large scores otherwise. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- The vectors with a score above `a`. -/
def wide (v : Fin r → Ev r) (a : ℝ) : Set (Ev r) := {y | ∃ i, a < ⟪v i, y⟫}

theorem wide_meas (v : Fin r → Ev r) (a : ℝ) : MeasurableSet (wide v a) := by
  have e : wide v a = ⋃ i, {y | a < ⟪v i, y⟫} := by ext y; simp [wide]
  rw [e]; exact MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (by fun_prop)

theorem wide_prob {v : Fin r → Ev r} (hv : ∀ i, ‖v i‖ = 1) (a : ℝ) : (stdGaussian (Ev r)).real (wide v a) ≤ r * tail a := by
  have e : wide v a = ⋃ i ∈ Finset.univ, {y | a < ⟪v i, y⟫} := by ext y; simp [wide]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  simp [score_tail (hv _)]

theorem wide_ball {v : Fin r → Ev r} (hv : ∀ i, ‖v i‖ = 1) {a : ℝ} (ha : 1 ≤ a) : Disjoint (wide v a) (Metric.ball 0 1) := by
  refine Set.disjoint_left.mpr fun y ⟨i, hi⟩ hy => ?_
  have h1 : ‖y‖ < 1 := by simpa using hy
  have h2 := (abs_le.mp (abs_real_inner_le_norm (v i) y)).2
  rw [hv, one_mul] at h2; linarith

/-- The scores of a Gaussian row under a frame are standard. -/
theorem row_law {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) : MeasurePreserving (fun x : Ev d => app Uᵀ x) (stdGaussian (Ev d)) (stdGaussian (Ev r)) := by
  have hm : Measurable fun x : Ev d => app Uᵀ x := (app_cont.comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨hm, ?_⟩
  have := Measure.isProbabilityMeasure_map (μ := stdGaussian (Ev d)) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h1 (x : Ev d) : ⟪app Uᵀ x, t⟫ = ⟪x, app U t⟫ := by rw [inner_app, transpose_transpose]
  simp_rw [h1]
  rw [← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, app_norm hU]

/-- The squared overlap of two frames. -/
def lap (U V : Matrix (Fin d) (Fin r) ℝ) : ℝ := ∑ i, ∑ j, ⟪app U (EuclideanSpace.single i 1), app V (EuclideanSpace.single j 1)⟫ ^ 2

theorem lap_nonneg (U V : Matrix (Fin d) (Fin r) ℝ) : 0 ≤ lap U V := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem lap_entry (U V : Matrix (Fin d) (Fin r) ℝ) (i j : Fin r) : ⟪app U (EuclideanSpace.single i 1), app V (EuclideanSpace.single j 1)⟫ = (Uᵀ * V) i j := by
  rw [inner_app, ← app_mul, EuclideanSpace.inner_single_left]
  simp [app]

theorem lap_bound (U V : Matrix (Fin d) (Fin r) ℝ) (x y : Ev r) : |⟪x, app (Uᵀ * V) y⟫| ≤ √(lap U V) * (‖x‖ * ‖y‖) := by
  have h1 : ‖app (Uᵀ * V) y‖ ≤ √(lap U V) * ‖y‖ := by
    rw [← Real.sqrt_sq (norm_nonneg y), ← Real.sqrt_mul (lap_nonneg U V)]
    refine Real.le_sqrt_of_sq_le ?_
    rw [EuclideanSpace.real_norm_sq_eq, lap, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [lap_entry]
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (Uᵀ * V) i j) fun j => y j
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc ‖x‖ * ‖app (Uᵀ * V) y‖ ≤ ‖x‖ * (√(lap U V) * ‖y‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg x)
    _ = _ := by ring

/-- The mean product of two bounded weights, by pairs of large scores. -/
theorem twin_far {v : Fin r → Ev r} {a μ : ℝ} (hμ : 0 ≤ μ) {g : Ev r → ℝ} (hg : Bdd g) (h : ∀ y, |g y| ≤ (wide v a).indicator (fun _ => 1) y + μ)
    {U V : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∫ x, g (app Uᵀ x) * g (app Vᵀ x) ∂(stdGaussian (Ev d)) ≤
      ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) + 2 * μ * (stdGaussian (Ev r)).real (wide v a) + μ ^ 2 := by
  set γ := stdGaussian (Ev d)
  have hm (W : Matrix (Fin d) (Fin r) ℝ) : Measurable fun x : Ev d => app Wᵀ x := (app_cont.comp (continuous_const.prodMk continuous_id)).measurable
  let I (W : Matrix (Fin d) (Fin r) ℝ) (x : Ev d) : ℝ := ((fun x : Ev d => app Wᵀ x) ⁻¹' wide v a).indicator (fun _ => 1) x
  have hI (W) (x) : (wide v a).indicator (fun _ => (1:ℝ)) (app Wᵀ x) = I W x := rfl
  have hI0 (W) (x) : 0 ≤ I W x := indicator_nonneg (fun _ _ => zero_le_one) _
  have hms (W : Matrix (Fin d) (Fin r) ℝ) : MeasurableSet ((fun x : Ev d => app Wᵀ x) ⁻¹' wide v a) := hm W (wide_meas v a)
  have iI (W) : Integrable (I W) γ := (integrable_const _).indicator (hms W)
  have eI {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) : ∫ x, I W x ∂γ = (stdGaussian (Ev r)).real (wide v a) := by
    rw [show ∫ x, I W x ∂γ = _ from integral_indicator_one (hms W), measureReal_def, measureReal_def, (row_law hW).measure_preimage (wide_meas v a).nullMeasurableSet]
  let P : Set (Ev d) := ((fun x : Ev d => app Uᵀ x) ⁻¹' wide v a) ∩ ((fun x : Ev d => app Vᵀ x) ⁻¹' wide v a)
  have hP : MeasurableSet P := (hms U).inter (hms V)
  have iP : Integrable (P.indicator fun _ => (1:ℝ)) γ := (integrable_const _).indicator hP
  have eP : ∫ x, P.indicator (fun _ => (1:ℝ)) x ∂γ ≤ ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) := by
    rw [show ∫ x, P.indicator (fun _ => (1:ℝ)) x ∂γ = _ from integral_indicator_one hP]
    have hsub : P ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin r)), ⋃ j ∈ (Finset.univ : Finset (Fin r)), {x | a < ⟪app U (v i), x⟫ ∧ a < ⟪app V (v j), x⟫} := by
      rintro x ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      simp only [mem_iUnion]
      exact ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, by rw [inner_app]; exact hi, by rw [inner_app]; exact hj⟩
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i _ => measureReal_biUnion_finset_le _ _))
  have i1 : Integrable (fun x => P.indicator (fun _ => (1:ℝ)) x + μ * I U x) γ := iP.add ((iI U).const_mul μ)
  have i2 : Integrable (fun x => P.indicator (fun _ => (1:ℝ)) x + μ * I U x + μ * I V x) γ := i1.add ((iI V).const_mul μ)
  have ig : Bdd fun x : Ev d => g (app Uᵀ x) * g (app Vᵀ x) := Bdd.mul ⟨hg.1.comp (hm U), hg.2.imp fun B hB x => hB _⟩ ⟨hg.1.comp (hm V), hg.2.imp fun B hB x => hB _⟩
  calc _ ≤ ∫ x, (P.indicator (fun _ => (1:ℝ)) x + μ * I U x + μ * I V x + μ ^ 2) ∂γ := by
        refine integral_mono ig.int (i2.add (integrable_const _)) fun x => ?_
        simp only
        have h1 := h (app Uᵀ x)
        have h2 := h (app Vᵀ x)
        rw [hI] at h1 h2
        have h3 : P.indicator (fun _ => (1:ℝ)) x = I U x * I V x := by
          simp only [I, P]; rw [← inter_indicator_mul]; simp
        rw [h3]
        calc _ ≤ |g (app Uᵀ x)| * |g (app Vᵀ x)| := (le_abs_self _).trans (abs_mul _ _).le
          _ ≤ (I U x + μ) * (I V x + μ) := mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg (hI0 U x) hμ)
          _ = _ := by ring
    _ = ∫ x, P.indicator (fun _ => (1:ℝ)) x ∂γ + 2 * μ * (stdGaussian (Ev r)).real (wide v a) + μ ^ 2 := by
        rw [integral_add i2 (integrable_const _), integral_add i1 ((iI V).const_mul μ), integral_add iP ((iI U).const_mul μ), integral_const_mul, integral_const_mul, eI hU, eI hV]
        simp; ring
    _ ≤ _ := by linarith

set_option maxHeartbeats 1000000 in
/-- **The weights.** -/
theorem reweight (hr : 0 < r) : ∃ C : ℝ, 1 ≤ C ∧ ∀ v : Fin r → Ev r, (∀ i, ‖v i‖ = 1) → ∀ a q : ℝ, 1 ≤ a → 0 < q → r * tail a ≤ q ^ 4 → C * q ^ 3 ≤ 1 → q ^ 4 ≤ 1 / 2 →
    ∃ f : Ev r → ℝ, Bdd f ∧ (∀ y, 0 ≤ f y) ∧ (∀ y ∈ wide v a, f y = 0) ∧ ∫ y, f y ∂(stdGaussian (Ev r)) = 1 ∧
      ∀ {d : ℕ} {U V : Matrix (Fin d) (Fin r) ℝ}, Uᵀ * U = 1 → Vᵀ * V = 1 →
        (√(lap U V) ≤ (1 / 64) ^ 2 → ∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1 ≤ C * q ^ 6 * lap U V) ∧
        ∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1 ≤ ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) + C * q ^ 6 := by
  obtain ⟨C1, hC1, hw⟩ := weight_exists hr
  obtain ⟨C2, hC2, hn⟩ := smooth_near r
  refine ⟨C1 + 4 * C2 * C1 ^ 2 + 12 * C1 ^ 2 + 6 * r ^ 2, by nlinarith [mul_nonneg hC2 (sq_nonneg C1), sq_nonneg C1, sq_nonneg (r:ℝ)], fun v hv a q ha hq hp hC hq4 => ?_⟩
  have hC10 : 0 < C1 := by linarith
  have hq3 : 0 < q ^ 3 := by positivity
  have hCq : C1 * q ^ 3 ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hC2 (sq_nonneg C1), sq_nonneg C1, sq_nonneg (r:ℝ)]) hq3.le) hC
  obtain ⟨g, hg, h1, h2, h3, h4, h5, h6⟩ := hw (wide v a) q (wide_meas v a) (wide_ball hv ha) hq ((wide_prob hv a).trans hp) hCq
  set π := (stdGaussian (Ev r)).real (wide v a) with hπ
  have hπ0 : 0 ≤ π := measureReal_nonneg
  have hπq : π ≤ q ^ 4 := (wide_prob hv a).trans hp
  have hπ1 : π ≤ 1 / 2 := hπq.trans hq4
  have hs : 0 < 1 - π := by linarith
  have hs2 : 1 / 4 ≤ (1 - π) ^ 2 := by nlinarith
  have hq1 : q ≤ 1 := by
    by_contra hh
    have : 1 ≤ q ^ 4 := one_le_pow₀ (not_le.mp hh).le
    linarith
  let f (y : Ev r) : ℝ := (1 - π)⁻¹ * (1 - g y)
  have hf : Bdd f := (Bdd.const _).mul ((Bdd.const 1).sub hg)
  refine ⟨f, hf, fun y => mul_nonneg (inv_pos.mpr hs).le (by linarith [h1 y]), fun y hy => by simp only [f, h2 y hy]; ring, ?_, fun {d U V} hU hV => ?_⟩
  · show ∫ y, (1 - π)⁻¹ * (1 - g y) ∂_ = 1
    rw [integral_const_mul, integral_sub (integrable_const _) hg.int, h3]
    simp; exact inv_mul_cancel₀ hs.ne'
  have hm (W : Matrix (Fin d) (Fin r) ℝ) : Measurable fun x : Ev d => app Wᵀ x := (app_cont.comp (continuous_const.prodMk continuous_id)).measurable
  have hb (W : Matrix (Fin d) (Fin r) ℝ) : Bdd fun x : Ev d => g (app Wᵀ x) := ⟨hg.1.comp (hm W), hg.2.imp fun B hB x => hB _⟩
  have hW {W : Matrix (Fin d) (Fin r) ℝ} (hW : Wᵀ * W = 1) : ∫ x, g (app Wᵀ x) ∂(stdGaussian (Ev d)) = π := by
    rw [← h3, ← (row_law hW).map_eq, integral_map (hm W).aemeasurable hg.1.aestronglyMeasurable]
  have key : ∫ x, f (app Uᵀ x) * f (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1 = (∫ x, g (app Uᵀ x) * g (app Vᵀ x) ∂(stdGaussian (Ev d)) - π ^ 2) / (1 - π) ^ 2 := by
    have e : (fun x : Ev d => f (app Uᵀ x) * f (app Vᵀ x)) = fun x => ((1 - π) ^ 2)⁻¹ * ((1 - g (app Uᵀ x) - g (app Vᵀ x)) + g (app Uᵀ x) * g (app Vᵀ x)) := by
      funext x; simp only [f]; field_simp; ring
    have i1 : Integrable (fun x : Ev d => 1 - g (app Uᵀ x)) (stdGaussian (Ev d)) := (integrable_const _).sub (hb U).int
    have i2 : Integrable (fun x : Ev d => 1 - g (app Uᵀ x) - g (app Vᵀ x)) (stdGaussian (Ev d)) := i1.sub (hb V).int
    rw [e, integral_const_mul, integral_add i2 ((hb U).mul (hb V)).int, integral_sub i1 (hb V).int, integral_sub (integrable_const _) (hb U).int, hW hU, hW hV]
    simp; field_simp; ring
  rw [key]
  have hlap := lap_nonneg U V
  have hsum : 0 ≤ ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => meet_nonneg _ _ _
  have hq6 : 0 < q ^ 6 := by positivity
  have hq46 : q ^ 7 ≤ q ^ 6 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  have hq86 : q ^ 8 ≤ q ^ 6 := pow_le_pow_of_le_one hq.le hq1 (by norm_num)
  constructor
  · intro hl
    set s := √(√(lap U V)) with hsd
    have hs' : s ^ 2 = √(lap U V) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hs4 : s ^ 4 = lap U V := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs', Real.sq_sqrt hlap]
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hs1 : s ≤ 1 / 64 := by rw [← hs'] at hl; exact (pow_le_pow_iff_left₀ hs0 (by norm_num) two_ne_zero).mp hl
    have t1 := twin_le hU hV (s := s) (by nlinarith) (fun x y => by rw [hs']; exact lap_bound U V x y) hg
    have t2 := t1.trans (hn s hs0 hs1 g hg h4)
    rw [h3, hs4] at t2
    set J := ∫ y, |g y| * Real.exp (‖y‖ ^ 2 / 32) ∂(stdGaussian (Ev r)) with hJ
    have hJ0 : 0 ≤ J := integral_nonneg fun y => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
    have hJ2 : J ^ 2 ≤ C1 ^ 2 * q ^ 6 := (pow_le_pow_left₀ hJ0 h6 2).trans (le_of_eq (by ring))
    have t3 : C2 * lap U V * J ^ 2 ≤ C2 * lap U V * (C1 ^ 2 * q ^ 6) := mul_le_mul_of_nonneg_left hJ2 (mul_nonneg hC2 hlap)
    have t5 : 0 ≤ q ^ 6 * lap U V := by positivity
    set K := C1 + 4 * C2 * C1 ^ 2 + 12 * C1 ^ 2 + 6 * (r:ℝ) ^ 2 with hK
    have hK1 : 4 * (C2 * C1 ^ 2) ≤ K := by
      have := sq_nonneg C1
      have := sq_nonneg (r:ℝ)
      linarith
    rw [div_le_iff₀ (by positivity)]
    calc _ ≤ C2 * lap U V * (C1 ^ 2 * q ^ 6) := by linarith
      _ = 4 * (C2 * C1 ^ 2) * (q ^ 6 * lap U V) * (1 / 4) := by ring
      _ ≤ K * (q ^ 6 * lap U V) * (1 / 4) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 t5) (by norm_num)
      _ ≤ K * (q ^ 6 * lap U V) * (1 - π) ^ 2 := mul_le_mul_of_nonneg_left hs2 (mul_nonneg (by linarith [mul_nonneg hC2 (sq_nonneg C1)]) t5)
      _ = _ := by ring
  · have t1 := twin_far (d := d) (μ := C1 * q ^ 3) (by positivity) hg h5 hU hV
    set H := ∑ i, ∑ j, meet a (app U (v i)) (app V (v j)) with hH
    have hH1 : H ≤ r * q ^ 4 := by
      have : H ≤ ∑ _i : Fin r, ∑ _j : Fin r, tail a := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => meet_le a (by rw [app_norm hU, hv])
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      exact this.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg r))
    have t2 : 2 * (C1 * q ^ 3) * π ≤ 2 * C1 * q ^ 6 := by
      calc _ ≤ 2 * (C1 * q ^ 3) * q ^ 4 := by gcongr
        _ = 2 * C1 * q ^ 7 := by ring
        _ ≤ _ := by gcongr
    have hb : ((1 - π) ^ 2)⁻¹ ≤ 1 + 6 * π := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      nlinarith [mul_nonneg hπ0 hπ0, mul_nonneg (mul_nonneg hπ0 hπ0) hπ0, mul_nonneg hπ0 (by linarith : 0 ≤ 1 / 2 - π), mul_nonneg (mul_nonneg hπ0 hπ0) (by linarith : 0 ≤ 1 / 2 - π)]
    have t3 : H * (6 * π) ≤ 6 * r ^ 2 * q ^ 6 := by
      calc _ ≤ (r * q ^ 4) * (6 * q ^ 4) := by gcongr
        _ = 6 * r * q ^ 8 := by ring
        _ ≤ 6 * r ^ 2 * q ^ 6 := by
            have : (r:ℝ) ≤ r ^ 2 := by have : (1:ℝ) ≤ r := by exact_mod_cast hr
                                       nlinarith
            gcongr
    have hin : 0 < ((1 - π) ^ 2)⁻¹ := by positivity
    have hin4 : ((1 - π) ^ 2)⁻¹ ≤ 4 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    rw [div_eq_mul_inv]
    calc _ ≤ (H + (2 * C1 * q ^ 6 + C1 ^ 2 * q ^ 6)) * ((1 - π) ^ 2)⁻¹ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg π]) hin.le
      _ = H * ((1 - π) ^ 2)⁻¹ + (2 * C1 * q ^ 6 + C1 ^ 2 * q ^ 6) * ((1 - π) ^ 2)⁻¹ := by ring
      _ ≤ H * (1 + 6 * π) + (2 * C1 * q ^ 6 + C1 ^ 2 * q ^ 6) * 4 := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hC2 (sq_nonneg C1)) hq6.le, mul_nonneg (mul_nonneg hC10.le (by linarith : 0 ≤ C1 - 1)) hq6.le, mul_pos hC10 hq6]
end Multi
#print axioms Multi.reweight
