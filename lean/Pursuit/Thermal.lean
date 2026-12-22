import Mathlib.Probability.Moments.Tilted
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! One Gibbs measure with a linear term of variable strength. The logarithm of the normalizer is
convex, its slope is the mean of the linear term, and the integrated variance is the change of
the slope. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
noncomputable section
namespace Projection.Gibbs
variable {S : Type} [MeasurableSpace S] {G : Measure S} [NeZero G] {H g : S → ℝ}

/-- The Gibbs measure with energy `H + x g`. -/
def law (G : Measure S) (H g : S → ℝ) (x : ℝ) : Measure S := G.tilted fun σ => H σ + x * g σ

/-- The logarithm of the normalizer. -/
def free (G : Measure S) (H g : S → ℝ) (x : ℝ) : ℝ := Real.log (∫ σ, Real.exp (H σ + x * g σ) ∂G)

/-- The mean of the linear term. -/
def mean (G : Measure S) (H g : S → ℝ) (x : ℝ) : ℝ := ∫ σ, g σ ∂law G H g x

/-- The variance of the linear term. -/
def spread (G : Measure S) (H g : S → ℝ) (x : ℝ) : ℝ := ∫ σ, (g σ - mean G H g x) ^ 2 ∂law G H g x

/-- All strengths are allowed. -/
def Dom (G : Measure S) (H g : S → ℝ) : Prop := ∀ x : ℝ, Integrable (fun σ => Real.exp (H σ + x * g σ)) G

namespace Dom
variable (h : Dom G H g)
include h

omit [NeZero G] in
theorem base : Integrable (fun σ => Real.exp (H σ)) G := by simpa using h 0

omit [NeZero G] in
theorem law_eq (x : ℝ) : law G H g x = (G.tilted H).tilted fun σ => x * g σ := by
  rw [tilted_tilted h.base]; rfl

theorem prob (x : ℝ) : IsProbabilityMeasure (law G H g x) := isProbabilityMeasure_tilted (h x)

omit [NeZero G] in
theorem all : integrableExpSet g (G.tilted H) = univ := by
  refine eq_univ_of_forall fun x => ?_
  change Integrable (fun σ => Real.exp (x * g σ)) (G.tilted H)
  rw [integrable_tilted_iff h.base]
  refine (h x).congr (Eventually.of_forall fun σ => ?_)
  simp only [smul_eq_mul]; rw [← Real.exp_add]

omit [NeZero G] in
theorem inner (x : ℝ) : x ∈ interior (integrableExpSet g (G.tilted H)) := by rw [h.all, interior_univ]; exact mem_univ x

omit [NeZero G] in
theorem memLp (x : ℝ) (p : NNReal) : MemLp g p (law G H g x) := by rw [h.law_eq]; exact memLp_tilted_mul (h.inner x) p

omit [NeZero G] in
theorem int (x : ℝ) : Integrable g (law G H g x) := by
  have := h.memLp x 1; exact memLp_one_iff_integrable.mp (by exact_mod_cast this)

theorem sq (x c : ℝ) : Integrable (fun σ => (g σ - c) ^ 2) (law G H g x) := by
  have := h.prob x
  have a := (h.memLp x 2).sub (memLp_const c)
  exact MemLp.integrable_sq (by exact_mod_cast a)

/-- **The slope lies below the secants.** -/
theorem secant (x y : ℝ) : (y - x) * mean G H g x ≤ free G H g y - free G H g x := by
  have := h.prob x
  have px : 0 < ∫ σ, Real.exp (H σ + x * g σ) ∂G := integral_exp_pos (h x)
  have py : 0 < ∫ σ, Real.exp (H σ + y * g σ) ∂G := integral_exp_pos (h y)
  have e : ∫ σ, Real.exp ((y - x) * g σ) ∂law G H g x = (∫ σ, Real.exp (H σ + y * g σ) ∂G) / ∫ σ, Real.exp (H σ + x * g σ) ∂G := by
    rw [law, integral_tilted, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, ← Real.exp_add]; ring_nf
  have i : Integrable (fun σ => Real.exp ((y - x) * g σ)) (law G H g x) := by
    rw [law, integrable_tilted_iff (h x)]
    refine (h y).congr (Eventually.of_forall fun σ => ?_)
    simp only [smul_eq_mul]; rw [← Real.exp_add]; ring_nf
  have j : Real.exp ((y - x) * mean G H g x) ≤ ∫ σ, Real.exp ((y - x) * g σ) ∂law G H g x := by
    set m := mean G H g x with hm
    have i1 : Integrable (fun σ => (y - x) * g σ - (y - x) * m) (law G H g x) := ((h.int x).const_mul _).sub (integrable_const _)
    have i2 : Integrable (fun σ => 1 + ((y - x) * g σ - (y - x) * m)) (law G H g x) := (integrable_const _).add i1
    have a : ∫ σ, Real.exp ((y - x) * m) * (1 + ((y - x) * g σ - (y - x) * m)) ∂law G H g x = Real.exp ((y - x) * m) := by
      rw [integral_const_mul, integral_add (integrable_const _) i1, integral_sub ((h.int x).const_mul _) (integrable_const _), integral_const_mul,
        show ∫ σ, g σ ∂law G H g x = m from rfl]
      simp
    rw [← a]
    refine integral_mono (i2.const_mul _) i fun σ => ?_
    have b := Real.add_one_le_exp ((y - x) * g σ - (y - x) * m)
    calc _ ≤ Real.exp ((y - x) * m) * Real.exp ((y - x) * g σ - (y - x) * m) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
  rw [e] at j
  rw [free, free, ← Real.log_div py.ne' px.ne', Real.le_log_iff_exp_le (div_pos py px)]
  exact j

omit [NeZero G] in
theorem mean_eq : mean G H g = deriv (cgf g (G.tilted H)) := by
  funext x; rw [mean, h.law_eq]; exact integral_tilted_mul_self (h.inner x)

omit [NeZero G] in
theorem spread_eq (x : ℝ) : spread G H g x = deriv (deriv (cgf g (G.tilted H))) x := by
  have a := variance_tilted_mul (h.inner x)
  rw [iteratedDeriv_succ, iteratedDeriv_one, variance_eq_integral (h.law_eq x ▸ (h.int x).aemeasurable)] at a
  rw [spread, mean, h.law_eq]; exact a

omit [NeZero G] in
theorem smooth : ContDiff ℝ 2 (cgf g (G.tilted H)) := by
  rw [contDiff_iff_contDiffAt]; exact fun x => (analyticAt_cgf (h.inner x)).contDiffAt

omit [NeZero G] in
theorem smooth' : ContDiff ℝ 1 (deriv (cgf g (G.tilted H))) := by
  have := (contDiff_succ_iff_deriv (n := 1)).mp (by exact_mod_cast h.smooth)
  exact this.2.2

omit [NeZero G] in
theorem mean_cont : Continuous (mean G H g) := by rw [h.mean_eq]; exact h.smooth'.continuous

omit [NeZero G] in
theorem spread_cont : Continuous (spread G H g) := by
  rw [funext h.spread_eq]; exact h.smooth'.continuous_deriv le_rfl

omit [NeZero G] in
/-- **The integrated variance.** -/
theorem spread_integral (a b : ℝ) : ∫ x in a..b, spread G H g x = mean G H g b - mean G H g a := by
  rw [funext h.spread_eq, h.mean_eq]
  exact intervalIntegral.integral_deriv_eq_sub (fun x _ => (h.smooth'.differentiable one_ne_zero) x)
    ((h.smooth'.continuous_deriv le_rfl).intervalIntegrable _ _)

/-- The mean distance from the mean. -/
theorem dist_le (x : ℝ) : (∫ σ, |g σ - mean G H g x| ∂law G H g x) ^ 2 ≤ spread G H g x := by
  have := h.prob x
  have a := variance_nonneg (fun σ => |g σ - mean G H g x|) (law G H g x)
  have m : MemLp (fun σ => |g σ - mean G H g x|) 2 (law G H g x) := by
    have b := ((h.memLp x 2).sub (memLp_const (mean G H g x))).abs
    exact_mod_cast b
  rw [variance_eq_sub m] at a
  simp only [Pi.pow_apply, sq_abs] at a
  exact sub_nonneg.mp a
end Dom
end Projection.Gibbs
#print axioms Projection.Gibbs.Dom.secant
#print axioms Projection.Gibbs.Dom.spread_integral
#print axioms Projection.Gibbs.Dom.dist_le
