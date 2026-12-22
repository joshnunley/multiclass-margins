import Pursuit.Fluct
import Pursuit.Thermal
/-! The linear term is close to its disorder average, on average over its strength. This is the
concentration step of Lemma 3, for one kernel. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {A Ω S : Type} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace S] {G : Measure S} [SigmaFinite G]

/-- Gibbs averages depend measurably on parameters. -/
theorem tilt_meas {E f : A → S → ℝ} (hE : Measurable (Function.uncurry E)) (hf : Measurable (Function.uncurry f)) :
    Measurable fun a => ∫ σ, f a σ ∂G.tilted (E a) := by
  have h (a : A) : ∫ σ, f a σ ∂G.tilted (E a) = (∫ σ, Real.exp (E a σ) * f a σ ∂G) / ∫ σ, Real.exp (E a σ) ∂G := by
    rw [integral_tilted]
    simp_rw [smul_eq_mul, div_mul_eq_mul_div]
    rw [integral_div]
  simp_rw [h]
  exact ((hE.exp.mul hf).stronglyMeasurable.integral_prod_right (ν := G)).measurable.div (hE.exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable

variable {H g : Ω → S → ℝ}

theorem line_meas (hH : Measurable (Function.uncurry H)) (hg : Measurable (Function.uncurry g)) :
    Measurable (Function.uncurry fun (a : Ω × ℝ) σ => H a.1 σ + a.2 * g a.1 σ) :=
  (hH.comp (measurable_fst.fst.prodMk measurable_snd)).add (measurable_fst.snd.mul (hg.comp (measurable_fst.fst.prodMk measurable_snd)))

theorem mean_meas (hH : Measurable (Function.uncurry H)) (hg : Measurable (Function.uncurry g)) :
    Measurable fun a : Ω × ℝ => mean G (H a.1) (g a.1) a.2 :=
  tilt_meas (A := Ω × ℝ) (E := fun a σ => H a.1 σ + a.2 * g a.1 σ) (f := fun a σ => g a.1 σ) (line_meas hH hg)
    (hg.comp (measurable_fst.fst.prodMk measurable_snd))

theorem spread_meas (hH : Measurable (Function.uncurry H)) (hg : Measurable (Function.uncurry g)) :
    Measurable fun a : Ω × ℝ => spread G (H a.1) (g a.1) a.2 :=
  tilt_meas (A := Ω × ℝ) (E := fun a σ => H a.1 σ + a.2 * g a.1 σ) (f := fun a σ => (g a.1 σ - mean G (H a.1) (g a.1) a.2) ^ 2) (line_meas hH hg)
    (((hg.comp (measurable_fst.fst.prodMk measurable_snd)).sub ((mean_meas (G := G) hH hg).comp measurable_fst)).pow_const 2)

theorem free_meas (hH : Measurable (Function.uncurry H)) (hg : Measurable (Function.uncurry g)) :
    Measurable fun a : Ω × ℝ => free G (H a.1) (g a.1) a.2 :=
  ((line_meas hH hg).exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable.log

theorem split {X : Type} [MeasurableSpace X] {μ : Measure X} {f k : X → ℝ≥0∞} (hf : Measurable f) (c d : ℝ≥0∞) :
    ∫⁻ x, (c * f x + d + k x) ∂μ = c * (∫⁻ x, f x ∂μ) + d * μ univ + ∫⁻ x, k x ∂μ := by
  have m : Measurable fun x => c * f x + d := (hf.const_mul c).add_const d
  rw [lintegral_add_left m, lintegral_add_left (hf.const_mul c), lintegral_const_mul c hf, lintegral_const]

variable {P : Measure Ω} [IsProbabilityMeasure P] [NeZero G]

/-- What is known about the disorder averages, with `v` the variance of the linear term. -/
structure Calm (P : Measure Ω) (G : Measure S) (H g : Ω → S → ℝ) (v δ : ℝ) : Prop where
  meas : Measurable (Function.uncurry H)
  meas' : Measurable (Function.uncurry g)
  dom : ∀ᵐ ω ∂P, Dom G (H ω) (g ω)
  int : ∀ x ∈ room, Integrable (fun ω => free G (H ω) (g ω) x) P
  int' : ∀ x ∈ room, Integrable (fun ω => mean G (H ω) (g ω) x) P
  conc : ∀ x ∈ room, ∫ ω, |free G (H ω) (g ω) x - ∫ ω', free G (H ω') (g ω') x ∂P| ∂P ≤ δ
  size : ∀ x ∈ room, |∫ ω, mean G (H ω) (g ω) x ∂P| ≤ 2 * v * x

variable {v δ : ℝ}

/-- The mean distance of the linear term from its mean over everything. -/
def drift (P : Measure Ω) (G : Measure S) (H g : Ω → S → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, ∫⁻ σ, ENNReal.ofReal |g ω σ - ∫ ω', mean G (H ω') (g ω') x ∂P| ∂law G (H ω) (g ω) x ∂P

namespace Calm
variable (h : Calm P G H g v δ)
include h

omit [SigmaFinite G] [IsProbabilityMeasure P] in
theorem slopes : Slopes P (fun x ω => free G (H ω) (g ω) x) (fun x ω => mean G (H ω) (g ω) x) δ (5 * v) where
  secant := h.dom.mono fun ω hω x _ y _ => hω.secant x y
  int := h.int
  int' := h.int'
  conc := h.conc
  slope := fun x hx => by
    have a := h.size x hx
    have b := h.size 1 (by constructor <;> norm_num)
    have : 0 ≤ v := by linarith [abs_nonneg (∫ ω, mean G (H ω) (g ω) 1 ∂P)]
    exact a.trans (by nlinarith [hx.2])

omit [IsProbabilityMeasure P] [SigmaFinite G] [NeZero G] in
theorem v_nonneg : 0 ≤ v := by
  have b := h.size 1 (by constructor <;> norm_num)
  linarith [abs_nonneg (∫ ω, mean G (H ω) (g ω) 1 ∂P)]

omit [NeZero G] in
/-- The variance inside one system, averaged over the disorder and the strength. -/
theorem inside : ∫⁻ x in Ioc (1:ℝ) 2, ∫⁻ ω, ENNReal.ofReal (spread G (H ω) (g ω) x) ∂P ≤ ENNReal.ofReal (6 * v) := by
  have m := (spread_meas (G := G) h.meas h.meas').ennreal_ofReal
  rw [lintegral_lintegral_swap (f := fun (x : ℝ) (ω : Ω) => ENNReal.ofReal (spread G (H ω) (g ω) x)) (m.comp measurable_swap).aemeasurable]
  have r1 : (1:ℝ) ∈ room := by constructor <;> norm_num
  have r2 : (2:ℝ) ∈ room := by constructor <;> norm_num
  have pos (ω : Ω) (x : ℝ) : 0 ≤ spread G (H ω) (g ω) x := integral_nonneg fun _ => sq_nonneg _
  have e : ∀ᵐ ω ∂P, ∫⁻ x in Ioc (1:ℝ) 2, ENNReal.ofReal (spread G (H ω) (g ω) x) = ENNReal.ofReal (mean G (H ω) (g ω) 2 - mean G (H ω) (g ω) 1) := by
    filter_upwards [h.dom] with ω hω
    rw [← hω.spread_integral 1 2, intervalIntegral.integral_of_le (by norm_num)]
    exact (ofReal_integral_eq_lintegral_ofReal (hω.spread_cont.intervalIntegrable 1 2).1 (Eventually.of_forall fun x => pos ω x)).symm
  rw [lintegral_congr_ae e]
  have p : ∀ᵐ ω ∂P, 0 ≤ mean G (H ω) (g ω) 2 - mean G (H ω) (g ω) 1 := by
    filter_upwards [h.dom] with ω hω
    rw [← hω.spread_integral 1 2]
    exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => pos ω x
  have i12 : Integrable (fun ω => mean G (H ω) (g ω) 2 - mean G (H ω) (g ω) 1) P := (h.int' 2 r2).sub (h.int' 1 r1)
  rw [← ofReal_integral_eq_lintegral_ofReal i12 p, integral_sub (h.int' 2 r2) (h.int' 1 r1)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := (abs_le.mp (h.size 1 r1)).1
  have b := (abs_le.mp (h.size 2 r2)).2
  linarith

/-- **The linear term is close to its disorder average.** -/
theorem drift_le {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) (hv : 0 < v) :
    ∫⁻ x in Ioc (1:ℝ) 2, drift P G H g x ≤ ENNReal.ofReal (4 * √v + 3 * δ / s + 10 * v * s) := by
  set c := √v with hc
  have c0 : 0 < c := Real.sqrt_pos.mpr hv
  have c2 : c * c = v := Real.mul_self_sqrt hv.le
  have d0 : 0 ≤ δ := (integral_nonneg fun _ => abs_nonneg _).trans (h.conc 1 (by constructor <;> norm_num))
  have pt : ∀ x ∈ Ioc (1:ℝ) 2, drift P G H g x ≤
      ENNReal.ofReal (1 / (2 * c)) * (∫⁻ ω, ENNReal.ofReal (spread G (H ω) (g ω) x) ∂P) + ENNReal.ofReal (c / 2) +
        ENNReal.ofReal (∫ ω, |mean G (H ω) (g ω) x - ∫ ω', mean G (H ω') (g ω') x ∂P| ∂P) := by
    intro x hx
    have rx : x ∈ room := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set m := ∫ ω', mean G (H ω') (g ω') x ∂P with hm
    have m1 : Measurable fun ω => ENNReal.ofReal (spread G (H ω) (g ω) x) := ((spread_meas (G := G) h.meas h.meas').comp measurable_prodMk_right).ennreal_ofReal
    have i1 : Integrable (fun ω => |mean G (H ω) (g ω) x - m|) P := ((h.int' x rx).sub (integrable_const _)).abs
    have a : ∀ᵐ ω ∂P, ∫⁻ σ, ENNReal.ofReal |g ω σ - m| ∂law G (H ω) (g ω) x ≤
        ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal (spread G (H ω) (g ω) x) + ENNReal.ofReal (c / 2) + ENNReal.ofReal |mean G (H ω) (g ω) x - m| := by
      filter_upwards [h.dom] with ω hω
      have := hω.prob x
      have z : 0 ≤ 1 / (2 * c) * spread G (H ω) (g ω) x := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
      have i2 : Integrable (fun σ => |g ω σ - m|) (law G (H ω) (g ω) x) := ((hω.int x).sub (integrable_const _)).abs
      have i3 : Integrable (fun σ => |g ω σ - mean G (H ω) (g ω) x|) (law G (H ω) (g ω) x) := ((hω.int x).sub (integrable_const _)).abs
      rw [← ofReal_integral_eq_lintegral_ofReal i2 (Eventually.of_forall fun _ => abs_nonneg _), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add z (by positivity), ← ENNReal.ofReal_add (add_nonneg z (by positivity)) (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have t : ∫ σ, |g ω σ - m| ∂law G (H ω) (g ω) x ≤ ∫ σ, |g ω σ - mean G (H ω) (g ω) x| ∂law G (H ω) (g ω) x + |mean G (H ω) (g ω) x - m| := by
        have k := integral_mono i2 (i3.add (integrable_const |mean G (H ω) (g ω) x - m|)) fun σ => abs_sub_le (g ω σ) (mean G (H ω) (g ω) x) m
        simp only [Pi.add_apply] at k
        rw [integral_add i3 (integrable_const _), integral_const, probReal_univ, one_smul] at k
        exact k
      refine t.trans (add_le_add ?_ le_rfl)
      set y := ∫ σ, |g ω σ - mean G (H ω) (g ω) x| ∂law G (H ω) (g ω) x with hy
      have q : y ^ 2 ≤ spread G (H ω) (g ω) x := hω.dist_le x
      have q2 : y ≤ 1 / (2 * c) * y ^ 2 + c / 2 := by
        have : 1 / (2 * c) * y ^ 2 + c / 2 - y = (y - c) ^ 2 / (2 * c) := by field_simp; ring
        have : 0 ≤ (y - c) ^ 2 / (2 * c) := by positivity
        linarith
      exact q2.trans (add_le_add (mul_le_mul_of_nonneg_left q (by positivity)) le_rfl)
    refine (lintegral_mono_ae a).trans ?_
    rw [split m1, measure_univ, mul_one, ofReal_integral_eq_lintegral_ofReal i1 (Eventually.of_forall fun _ => abs_nonneg _)]
  have mm : Measurable fun x => ∫⁻ ω, ENNReal.ofReal (spread G (H ω) (g ω) x) ∂P :=
    ((spread_meas (G := G) h.meas h.meas').ennreal_ofReal).lintegral_prod_left'
  calc _ ≤ ∫⁻ x in Ioc (1:ℝ) 2, (ENNReal.ofReal (1 / (2 * c)) * (∫⁻ ω, ENNReal.ofReal (spread G (H ω) (g ω) x) ∂P) + ENNReal.ofReal (c / 2) +
        ENNReal.ofReal (∫ ω, |mean G (H ω) (g ω) x - ∫ ω', mean G (H ω') (g ω') x ∂P| ∂P)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall pt))
    _ = ENNReal.ofReal (1 / (2 * c)) * (∫⁻ x in Ioc (1:ℝ) 2, ∫⁻ ω, ENNReal.ofReal (spread G (H ω) (g ω) x) ∂P) + ENNReal.ofReal (c / 2) +
        ∫⁻ x in Ioc (1:ℝ) 2, ENNReal.ofReal (∫ ω, |mean G (H ω) (g ω) x - ∫ ω', mean G (H ω') (g ω') x ∂P| ∂P) := by
        rw [split mm, Measure.restrict_apply_univ, Real.volume_Ioc]
        norm_num
    _ ≤ ENNReal.ofReal (1 / (2 * c)) * ENNReal.ofReal (6 * v) + ENNReal.ofReal (c / 2) + ENNReal.ofReal (3 * δ / s + 2 * (5 * v) * s) := by
        refine add_le_add (add_le_add (mul_le_mul_right h.inside _) le_rfl) ?_
        exact h.slopes.average (by linarith) hs hs'
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 1 / (2 * c) * (6 * v) = 3 * c := by rw [← c2]; field_simp; ring
        rw [this]; linarith
end Calm
end Projection.Gibbs
#print axioms Projection.Gibbs.Calm.drift_le
