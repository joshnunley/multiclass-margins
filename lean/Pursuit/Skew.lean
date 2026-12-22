import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
/-! Gaussian integration by parts for averages with a random density. A Gaussian field is
described by its shifts, and the direction of the shift may depend on the point where the
density is evaluated. No finite dimension or topology on that space is needed. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs

/-- A centered Gaussian field with variance `size`. Moving the randomness by `ε` in the
direction `t` has the density of a Gaussian shift. -/
structure Field (Ω T : Type) [MeasurableSpace Ω] [MeasurableSpace T] where
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  g : Ω → T → ℝ
  meas : Measurable (Function.uncurry g)
  size : T → ℝ
  size_meas : Measurable size
  size_nonneg : ∀ t, 0 ≤ size t
  move : ℝ → T → Ω → Ω
  still : ∀ t ω, move 0 t ω = ω
  move_meas : ∀ ε, Measurable fun p : T × Ω => move ε p.1 p.2
  shift : ∀ ε t, P.map (move ε t) = P.withDensity fun ω => ENNReal.ofReal (Real.exp (ε * g ω t - ε ^ 2 * size t / 2))

attribute [instance] Field.prob

variable {Ω T Y : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace Y] (φ : Field Ω T)

/-- Move the randomness in a direction chosen by the second coordinate. -/
def Field.act (t : Y → T) (ε : ℝ) (p : Ω × Y) : Ω × Y := (φ.move ε (t p.2) p.1, p.2)

/-- The density of the move. -/
def Field.dens (t : Y → T) (ε : ℝ) (p : Ω × Y) : ℝ := Real.exp (ε * φ.g p.1 (t p.2) - ε ^ 2 * φ.size (t p.2) / 2)

variable {t : Y → T}

theorem Field.act_meas (ht : Measurable t) (ε : ℝ) : Measurable (φ.act t ε) :=
  ((φ.move_meas ε).comp ((ht.comp measurable_snd).prodMk measurable_fst)).prodMk measurable_snd

theorem Field.at_meas (ht : Measurable t) : Measurable fun p : Ω × Y => φ.g p.1 (t p.2) :=
  φ.meas.comp (measurable_fst.prodMk (ht.comp measurable_snd))

theorem Field.dens_meas (ht : Measurable t) (ε : ℝ) : Measurable (φ.dens t ε) :=
  (((φ.at_meas ht).const_mul ε).sub (((φ.size_meas.comp (ht.comp measurable_snd)).const_mul _).div_const 2)).exp

/-- **The shift on the product space.** -/
theorem Field.skew (Γ : Measure Y) [SFinite Γ] (ht : Measurable t) (ε : ℝ) :
    (φ.P.prod Γ).map (φ.act t ε) = (φ.P.prod Γ).withDensity fun p => ENNReal.ofReal (φ.dens t ε p) := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hd := (φ.dens_meas ht ε).ennreal_ofReal
  rw [lintegral_map hf (φ.act_meas ht ε), lintegral_withDensity_eq_lintegral_mul _ hd hf,
    lintegral_prod_symm' (fun p => f (φ.act t ε p)) (hf.comp (φ.act_meas ht ε)), lintegral_prod_symm' _ (hd.mul hf)]
  refine lintegral_congr fun y => ?_
  have m1 : Measurable (φ.move ε (t y)) := (φ.move_meas ε).comp measurable_prodMk_left
  have m2 : Measurable fun ω => f (ω, y) := hf.comp measurable_prodMk_right
  have m3 : Measurable fun ω => ENNReal.ofReal (Real.exp (ε * φ.g ω (t y) - ε ^ 2 * φ.size (t y) / 2)) :=
    hd.comp (measurable_prodMk_right (y := y))
  have h := lintegral_map (μ := φ.P) m2 m1
  rw [φ.shift, lintegral_withDensity_eq_lintegral_mul _ m3 m2] at h
  exact h.symm

theorem Field.skew_integral (Γ : Measure Y) [SFinite Γ] (ht : Measurable t) (ε : ℝ) {Ψ : Ω × Y → ℝ} (hΨ : Measurable Ψ) :
    ∫ p, Ψ (φ.act t ε p) ∂(φ.P.prod Γ) = ∫ p, φ.dens t ε p * Ψ p ∂(φ.P.prod Γ) := by
  rw [← integral_map (φ.act_meas ht ε).aemeasurable hΨ.aestronglyMeasurable, φ.skew Γ ht ε,
    integral_withDensity_eq_integral_toReal_smul (φ.dens_meas ht ε).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ φ.dens t ε p from (Real.exp_pos _).le)]

theorem Field.skew_integrable (Γ : Measure Y) [SFinite Γ] (ht : Measurable t) (ε : ℝ) {Ψ : Ω × Y → ℝ} (hΨ : Measurable Ψ) :
    Integrable (fun p => Ψ (φ.act t ε p)) (φ.P.prod Γ) ↔ Integrable (fun p => φ.dens t ε p * Ψ p) (φ.P.prod Γ) := by
  have h1 := integrable_map_measure (μ := φ.P.prod Γ) (f := φ.act t ε) (g := Ψ) hΨ.aestronglyMeasurable (φ.act_meas ht ε).aemeasurable
  rw [φ.skew Γ ht ε, integrable_withDensity_iff_integrable_smul' (φ.dens_meas ht ε).ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h1
  refine h1.symm.trans (integrable_congr (Eventually.of_forall fun p => ?_))
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (show 0 ≤ φ.dens t ε p from (Real.exp_pos _).le)]

/-- **Integration by parts.** The density `W` and the observable `F` change along the shift by the
factor `A ε`, which is Lipschitz in `ε`. Its derivative at zero replaces the field. -/
theorem Field.parts (Γ : Measure Y) [SFinite Γ] (ht : Measurable t) {W F A' : Ω × Y → ℝ} {A : ℝ → Ω × Y → ℝ} {B C cap : ℝ}
    (hc : ∀ y, φ.size (t y) ≤ cap) (W0 : ∀ p, 0 ≤ W p) (Wm : Measurable W) (WI : Integrable W (φ.P.prod Γ)) (Fm : Measurable F) (FB : ∀ p, |F p| ≤ B)
    (Am : ∀ ε, Measurable (A ε)) (A'm : Measurable A')
    (hA : ∀ ε, |ε| ≤ 1 → ∀ᵐ p ∂(φ.P.prod Γ), F (φ.act t ε p) * W (φ.act t ε p) = W p * A ε p)
    (hR : ∀ ε, |ε| ≤ 2 → ∀ᵐ p ∂(φ.P.prod Γ), W (φ.act t ε p) ≤ C * W p)
    (lip : ∀ᵐ p ∂(φ.P.prod Γ), ∀ ε ε', |ε| ≤ 1 → |ε'| ≤ 1 → |A ε p - A ε' p| ≤ C * |ε - ε'|)
    (A0 : ∀ᵐ p ∂(φ.P.prod Γ), |A 0 p| ≤ B)
    (der : ∀ᵐ p ∂(φ.P.prod Γ), HasDerivAt (fun ε => A ε p) (A' p) 0) :
    Integrable (fun p => W p * (F p * φ.g p.1 (t p.2))) (φ.P.prod Γ) ∧
      Integrable (fun p => W p * A' p) (φ.P.prod Γ) ∧
      ∫ p, W p * (F p * φ.g p.1 (t p.2)) ∂(φ.P.prod Γ) = ∫ p, W p * A' p ∂(φ.P.prod Γ) := by
  set M := φ.P.prod Γ with hM
  have gm := φ.at_meas ht
  have sm : Measurable fun p : Ω × Y => φ.size (t p.2) := φ.size_meas.comp (ht.comp measurable_snd)
  -- exponential moments of the field
  have mom (a : ℝ) (ha : |a| ≤ 2) : Integrable (fun p => W p * Real.exp (a * φ.g p.1 (t p.2))) M := by
    have h1 : Integrable (fun p => W (φ.act t a p)) M := by
      refine (WI.const_mul C).mono' ((Wm.comp (φ.act_meas ht a)).aestronglyMeasurable) ?_
      filter_upwards [hR a ha] with p hp
      rwa [Real.norm_eq_abs, abs_of_nonneg (W0 _)]
    have h2 := ((φ.skew_integrable Γ ht a Wm).mp h1).const_mul (Real.exp (a ^ 2 * cap / 2))
    refine h2.mono' (Wm.mul (gm.const_mul a).exp).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (W0 p) (Real.exp_pos _).le), ← mul_assoc, mul_comm (W p)]
    refine mul_le_mul_of_nonneg_right ?_ (W0 p)
    rw [Field.dens, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (hc p.2) (sq_nonneg a)
    linarith
  have dom : Integrable (fun p => W p * (|B| * (1 + |cap|) * (Real.exp (2 * φ.g p.1 (t p.2)) + Real.exp (-2 * φ.g p.1 (t p.2))))) M := by
    have := ((mom 2 (by norm_num)).add (mom (-2) (by norm_num))).const_mul (|B| * (1 + |cap|))
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply]; ring
  -- the left side
  set u : ℝ → Ω × Y → ℝ := fun ε p => W p * F p * φ.dens t ε p with hu
  set u' : ℝ → Ω × Y → ℝ := fun ε p => W p * F p * (φ.dens t ε p * (φ.g p.1 (t p.2) - ε * φ.size (t p.2))) with hu'
  have um (ε : ℝ) : Measurable (u ε) := (Wm.mul Fm).mul (φ.dens_meas ht ε)
  have hu0 : u 0 = fun p => W p * F p := by ext p; simp [hu, Field.dens]
  have UI : Integrable (u 0) M := by
    rw [hu0]
    refine (WI.mul_const |B|).mono' (Wm.mul Fm).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W0 p)]
    exact mul_le_mul_of_nonneg_left ((FB p).trans (le_abs_self B)) (W0 p)
  have left := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := M) (F := u) (F' := u') (x₀ := 0)
    (Metric.ball_mem_nhds (0:ℝ) one_pos) (Eventually.of_forall fun ε => (um ε).aestronglyMeasurable) UI
    (((Wm.mul Fm).mul ((φ.dens_meas ht 0).mul (gm.sub (sm.const_mul 0)))).aestronglyMeasurable)
    (Eventually.of_forall fun p ε hε => ?_) dom (Eventually.of_forall fun p ε _ => ?_)
  rotate_left
  · have he : |ε| ≤ 1 := by rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε; exact hε.le
    set y := φ.g p.1 (t p.2) with hy
    have s0 := φ.size_nonneg (t p.2)
    have s1 : φ.size (t p.2) ≤ |cap| := (hc _).trans (le_abs_self _)
    have b1 : |ε * y| ≤ |y| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) he
    have b2 : φ.dens t ε p ≤ Real.exp |y| := by
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ ε ^ 2 * φ.size (t p.2) / 2 := by positivity
      linarith [le_abs_self (ε * y)]
    have b3 : |y - ε * φ.size (t p.2)| ≤ |y| + |cap| := by
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg s0]
      exact (mul_le_of_le_one_left s0 he).trans s1
    have b4 : |y| + |cap| ≤ (1 + |cap|) * Real.exp |y| := by
      have h1 := Real.add_one_le_exp |y|
      have h2 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
      nlinarith [abs_nonneg cap]
    have b5 : Real.exp |y| * Real.exp |y| ≤ Real.exp (2 * y) + Real.exp (-2 * y) := by
      rw [← Real.exp_add]
      rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h, show y + y = 2 * y by ring]; linarith [Real.exp_pos (-2 * y)]
      · rw [h, show -y + -y = -2 * y by ring]; linarith [Real.exp_pos (2 * y)]
    simp only [hu']
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (W0 p), abs_of_pos (show 0 < φ.dens t ε p from Real.exp_pos _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (W0 p)
    calc |F p| * (φ.dens t ε p * |y - ε * φ.size (t p.2)|)
        ≤ |B| * (Real.exp |y| * ((1 + |cap|) * Real.exp |y|)) :=
          mul_le_mul ((FB p).trans (le_abs_self B)) (mul_le_mul b2 (b3.trans b4) (abs_nonneg _) (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) (abs_nonneg _)
      _ = |B| * (1 + |cap|) * (Real.exp |y| * Real.exp |y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b5 (by positivity)
  · have h1 : HasDerivAt (fun ε : ℝ => ε * φ.g p.1 (t p.2) - ε ^ 2 * φ.size (t p.2) / 2) (φ.g p.1 (t p.2) - ε * φ.size (t p.2)) ε := by
      have a := (hasDerivAt_id ε).mul_const (φ.g p.1 (t p.2))
      have b := ((hasDerivAt_pow 2 ε).mul_const (φ.size (t p.2))).div_const 2
      refine (a.sub b).congr_deriv ?_
      simp; ring
    exact (h1.exp).const_mul _
  -- the right side
  set v : ℝ → Ω × Y → ℝ := fun ε p => W p * A ε p with hv
  have VI : Integrable (v 0) M := by
    refine (WI.mul_const |B|).mono' (Wm.mul (Am 0)).aestronglyMeasurable ?_
    filter_upwards [A0] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W0 p)]
    exact mul_le_mul_of_nonneg_left (hp.trans (le_abs_self B)) (W0 p)
  have right := hasDerivAt_integral_of_dominated_loc_of_lip (μ := M) (F := v) (F' := fun p => W p * A' p) (x₀ := 0)
    (bound := fun p => W p * |C|) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun ε => (Wm.mul (Am ε)).aestronglyMeasurable) VI (Wm.mul A'm).aestronglyMeasurable
    (by
      filter_upwards [lip] with p hp
      refine LipschitzOnWith.of_dist_le_mul fun ε hε ε' hε' => ?_
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε hε'
      rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg (W0 p) (abs_nonneg C))]
      simp only [hv]
      rw [← mul_sub, abs_mul, abs_of_nonneg (W0 p), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hp ε ε' hε.le hε'.le).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (abs_nonneg _))) (W0 p))
    (WI.mul_const _) (by filter_upwards [der] with p hp using hp.const_mul _)
  -- the two sides agree
  have eq (ε : ℝ) (hε : |ε| ≤ 1) : ∫ p, u ε p ∂M = ∫ p, v ε p ∂M := by
    have h1 := φ.skew_integral Γ ht ε (Fm.mul Wm)
    simp only [Pi.mul_apply] at h1
    rw [integral_congr_ae (hA ε hε)] at h1
    rw [h1]
    exact integral_congr_ae (Eventually.of_forall fun p => by simp only [hu]; ring)
  have ev : (fun ε => ∫ p, u ε p ∂M) =ᶠ[𝓝 0] fun ε => ∫ p, v ε p ∂M := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    exact eq ε hε.le
  have e0 : u' 0 = fun p => W p * (F p * φ.g p.1 (t p.2)) := by ext p; simp [hu', Field.dens]; ring
  have done := (left.2.congr_of_eventuallyEq ev.symm).unique right.2
  rw [e0] at left done
  exact ⟨left.1, right.1, done⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.Field.skew
#print axioms Projection.Gibbs.Field.parts
