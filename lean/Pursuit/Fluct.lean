import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
/-! Concentration of a random convex function gives concentration of its slope, on average over
the argument. Only secant inequalities are used. -/
open MeasureTheory Set Filter
open scoped Topology Interval ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The range of the amplitude, with room on both sides of `[1,2]`. -/
def room : Set ℝ := Icc (1 / 2) (5 / 2)

/-- A random function with random slopes below its secants. -/
structure Slopes (P : Measure Ω) (F F' : ℝ → Ω → ℝ) (δ M : ℝ) : Prop where
  secant : ∀ᵐ ω ∂P, ∀ x ∈ room, ∀ y ∈ room, (y - x) * F' x ω ≤ F y ω - F x ω
  int : ∀ x ∈ room, Integrable (F x) P
  int' : ∀ x ∈ room, Integrable (F' x) P
  conc : ∀ x ∈ room, ∫ ω, |F x ω - ∫ ω', F x ω' ∂P| ∂P ≤ δ
  slope : ∀ x ∈ room, |∫ ω, F' x ω ∂P| ≤ M

variable {F F' : ℝ → Ω → ℝ} {δ M : ℝ}

namespace Slopes

omit [IsProbabilityMeasure P] in
theorem mean_secant (h : Slopes P F F' δ M) {x y : ℝ} (hx : x ∈ room) (hy : y ∈ room) :
    (y - x) * ∫ ω, F' x ω ∂P ≤ ∫ ω, F y ω ∂P - ∫ ω, F x ω ∂P := by
  rw [← integral_const_mul, ← integral_sub (h.int y hy) (h.int x hx)]
  exact integral_mono_ae ((h.int' x hx).const_mul _) ((h.int y hy).sub (h.int x hx)) (h.secant.mono fun ω hω => hω x hx y hy)

omit [IsProbabilityMeasure P] in
theorem mean_lip (h : Slopes P F F' δ M) {x y : ℝ} (hx : x ∈ room) (hy : y ∈ room) :
    |∫ ω, F y ω ∂P - ∫ ω, F x ω ∂P| ≤ M * |y - x| := by
  have h1 := h.mean_secant hx hy
  have h2 := h.mean_secant hy hx
  have a1 : -(M * |y - x|) ≤ (y - x) * ∫ ω, F' x ω ∂P := by
    refine (abs_le.mp ?_).1
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (h.slope x hx) (abs_nonneg _)
  have a2 : -(M * |y - x|) ≤ (x - y) * ∫ ω, F' y ω ∂P := by
    refine (abs_le.mp ?_).1
    rw [abs_mul, mul_comm, abs_sub_comm x]; exact mul_le_mul_of_nonneg_right (h.slope y hy) (abs_nonneg _)
  rw [abs_le]; constructor <;> linarith

/-- The bound at one argument, with step `s`. -/
theorem at_point (h : Slopes P F F' δ M) {x s : ℝ} (hs : 0 < s) (hx : x ∈ room) (hx1 : x + s ∈ room) (hx2 : x - s ∈ room) :
    ∫ ω, |F' x ω - ∫ ω', F' x ω' ∂P| ∂P ≤
      ((∫ ω, F (x + s) ω ∂P - ∫ ω, F x ω ∂P) - (∫ ω, F x ω ∂P - ∫ ω, F (x - s) ω ∂P)) / s + 3 * δ / s := by
  set m : ℝ → ℝ := fun y => ∫ ω, F y ω ∂P with hm
  have b1 := h.mean_secant hx hx1
  have b2 := h.mean_secant hx hx2
  rw [add_sub_cancel_left] at b1
  rw [show x - s - x = -s by ring] at b2
  have i (y : ℝ) (hy : y ∈ room) : Integrable (fun ω => |F y ω - m y|) P := ((h.int y hy).sub (integrable_const _)).abs
  have key : ∀ᵐ ω ∂P, |F' x ω - ∫ ω', F' x ω' ∂P| ≤ ((m (x + s) - m x) - (m x - m (x - s))) / s +
      (|F (x + s) ω - m (x + s)| + |F x ω - m x| + |F (x - s) ω - m (x - s)|) / s := by
    filter_upwards [h.secant] with ω hω
    have c1 := hω x hx _ hx1
    have c2 := hω x hx _ hx2
    rw [add_sub_cancel_left] at c1
    rw [show x - s - x = -s by ring] at c2
    rw [← add_div, le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs]
    have d1 := abs_le.mp (le_refl |F (x + s) ω - m (x + s)|)
    have d2 := abs_le.mp (le_refl |F x ω - m x|)
    have d3 := abs_le.mp (le_refl |F (x - s) ω - m (x - s)|)
    simp only [hm] at d1 d2 d3 ⊢
    rw [abs_le]
    constructor <;> nlinarith [d1.1, d1.2, d2.1, d2.2, d3.1, d3.2]
  have j1 : Integrable (fun ω => |F (x + s) ω - m (x + s)| + |F x ω - m x|) P := (i _ hx1).add (i _ hx)
  have j2 : Integrable (fun ω => |F (x + s) ω - m (x + s)| + |F x ω - m x| + |F (x - s) ω - m (x - s)|) P := j1.add (i _ hx2)
  have j3 : Integrable (fun ω => (|F (x + s) ω - m (x + s)| + |F x ω - m x| + |F (x - s) ω - m (x - s)|) / s) P := j2.div_const s
  have j4 : Integrable (fun ω => ((m (x + s) - m x) - (m x - m (x - s))) / s +
      (|F (x + s) ω - m (x + s)| + |F x ω - m x| + |F (x - s) ω - m (x - s)|) / s) P := (integrable_const _).add j3
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) j4 key).trans ?_
  have e : ∫ ω, (((m (x + s) - m x) - (m x - m (x - s))) / s +
      (|F (x + s) ω - m (x + s)| + |F x ω - m x| + |F (x - s) ω - m (x - s)|) / s) ∂P =
      ((m (x + s) - m x) - (m x - m (x - s))) / s +
        (∫ ω, |F (x + s) ω - m (x + s)| ∂P + ∫ ω, |F x ω - m x| ∂P + ∫ ω, |F (x - s) ω - m (x - s)| ∂P) / s := by
    rw [integral_add (integrable_const _) j3, integral_const, probReal_univ, one_smul, integral_div, integral_add j1 (i _ hx2),
      integral_add (i _ hx1) (i _ hx)]
  rw [e]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hs.le)
  linarith [h.conc _ hx1, h.conc _ hx, h.conc _ hx2]

/-- **Average over the argument.** -/
theorem average (h : Slopes P F F' δ M) (hM : 0 ≤ M) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1 / 2) :
    ∫⁻ x in Ioc (1:ℝ) 2, ENNReal.ofReal (∫ ω, |F' x ω - ∫ ω', F' x ω' ∂P| ∂P) ≤ ENNReal.ofReal (3 * δ / s + 2 * M * s) := by
  set m : ℝ → ℝ := fun y => ∫ ω, F y ω ∂P with hm
  have rm {x : ℝ} (h1 : 1 / 2 ≤ x) (h2 : x ≤ 5 / 2) : x ∈ room := ⟨h1, h2⟩
  have cm : ContinuousOn m room := by
    refine LipschitzOnWith.continuousOn (K := ⟨M, hM⟩) (LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_)
    rw [Real.dist_eq, Real.dist_eq]; exact h.mean_lip hy hx
  set d : ℝ → ℝ := fun x => m (x + s) - m x with hd
  have cd : ContinuousOn d (Icc (1 / 2) 2) := by
    refine ContinuousOn.sub (cm.comp (by fun_prop) fun x hx => ?_) (cm.mono fun x hx => ?_)
    · exact rm (by linarith [hx.1]) (by linarith [hx.2])
    · exact rm hx.1 (by linarith [hx.2])
  have di {a b : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 2) (hb : b ∈ Icc (1 / 2 : ℝ) 2) : IntervalIntegrable d volume a b :=
    (cd.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  have db {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 2) : |d x| ≤ M * s := by
    have := h.mean_lip (rm hx.1 (by linarith [hx.2])) (rm (show 1 / 2 ≤ x + s by linarith [hx.1]) (by linarith [hx.2]))
    rwa [add_sub_cancel_left, abs_of_pos hs] at this
  have shifted : IntervalIntegrable (fun x => d (x - s)) volume 1 2 := by
    refine ContinuousOn.intervalIntegrable (cd.comp (by fun_prop) fun x hx => ?_)
    rw [uIcc_of_le (by norm_num)] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have p1 : (1:ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have p2 : (2:ℝ) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have p3 : (1 - s) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> linarith
  have p4 : (2 - s) ∈ Icc (1 / 2 : ℝ) 2 := by constructor <;> linarith
  have main : ∫ x in (1:ℝ)..2, (d x - d (x - s)) ≤ 2 * (M * s) * s := by
    rw [intervalIntegral.integral_sub (di p1 p2) shifted, intervalIntegral.integral_comp_sub_right (fun x => d x) s]
    have e : (∫ x in (1:ℝ)..2, d x) - ∫ x in (1 - s)..(2 - s), d x = (∫ x in (2 - s)..2, d x) - ∫ x in (1 - s)..1, d x := by
      have a := intervalIntegral.integral_add_adjacent_intervals (di p3 p1) (di p1 p2)
      have b := intervalIntegral.integral_add_adjacent_intervals (di p3 p4) (di p4 p2)
      linarith
    rw [e]
    have b1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 2 - s) (b := 2) (C := M * s) (f := d) fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact db ⟨by linarith [hx.1], hx.2⟩
    have b2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - s) (b := 1) (C := M * s) (f := d) fun x hx => by
      rw [uIoc_of_le (by linarith)] at hx
      exact db ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [Real.norm_eq_abs, show (2:ℝ) - (2 - s) = s by ring, abs_of_pos hs] at b1
    rw [Real.norm_eq_abs, show (1:ℝ) - (1 - s) = s by ring, abs_of_pos hs] at b2
    linarith [(abs_le.mp b1).2, (abs_le.mp b2).1]
  have gi : IntervalIntegrable (fun x => (d x - d (x - s)) / s + 3 * δ / s) volume 1 2 :=
    (((di p1 p2).sub shifted).div_const s).add intervalIntegrable_const
  have pt : ∀ x ∈ Ioc (1:ℝ) 2, ∫ ω, |F' x ω - ∫ ω', F' x ω' ∂P| ∂P ≤ (d x - d (x - s)) / s + 3 * δ / s := fun x hx => by
    have := h.at_point hs (rm (by linarith [hx.1]) (by linarith [hx.2])) (rm (by linarith [hx.1]) (by linarith [hx.2]))
      (rm (show 1 / 2 ≤ x - s by linarith [hx.1]) (by linarith [hx.2]))
    simp only [hd, sub_add_cancel]
    exact this
  have fin : ∫ x in (1:ℝ)..2, ((d x - d (x - s)) / s + 3 * δ / s) ≤ 3 * δ / s + 2 * M * s := by
    rw [intervalIntegral.integral_add (((di p1 p2).sub shifted).div_const s) intervalIntegrable_const, intervalIntegral.integral_div,
      intervalIntegral.integral_const]
    have : (∫ x in (1:ℝ)..2, (d x - d (x - s))) / s ≤ 2 * M * s := by
      rw [div_le_iff₀ hs]; linarith
    rw [smul_eq_mul]
    linarith
  rw [intervalIntegral.integral_of_le (by norm_num)] at fin
  calc _ ≤ ∫⁻ x in Ioc (1:ℝ) 2, ENNReal.ofReal ((d x - d (x - s)) / s + 3 * δ / s) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ENNReal.ofReal_le_ofReal (pt x hx)))
    _ = ENNReal.ofReal (∫ x in Ioc (1:ℝ) 2, ((d x - d (x - s)) / s + 3 * δ / s)) := by
        refine (ofReal_integral_eq_lintegral_ofReal gi.1 ?_).symm
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => (integral_nonneg fun _ => abs_nonneg _).trans (pt x hx))
    _ ≤ _ := ENNReal.ofReal_le_ofReal fin
end Slopes
end Projection.Gibbs
#print axioms Projection.Gibbs.Slopes.average
