import Pursuit.Skew
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Integration by parts for several replicas from one Gibbs measure. The energy may depend on
the Gaussian field in any smooth way, as long as a unit shift changes it by a bounded amount. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]

/-- A random energy, its change under a shift of the field, and the derivative of the change. -/
structure Energy (φ : Field Ω T) (G : Measure S) where
  E : Ω → S → ℝ
  meas : Measurable (Function.uncurry E)
  D : ℝ → Ω → T → S → ℝ
  D_meas : ∀ ε, Measurable fun q : (Ω × T) × S => D ε q.1.1 q.1.2 q.2
  D' : Ω → T → S → ℝ
  D'_meas : Measurable fun q : (Ω × T) × S => D' q.1.1 q.1.2 q.2
  rate : ℝ
  step : ∀ ε t ω σ, E (φ.move ε t ω) σ = E ω σ + D ε ω t σ
  lip : ∀ ω t σ ε ε', |ε| ≤ 2 → |ε'| ≤ 2 → |D ε ω t σ - D ε' ω t σ| ≤ rate * |ε - ε'|
  der : ∀ ω t σ, HasDerivAt (fun ε => D ε ω t σ) (D' ω t σ) 0
  fin : ∀ᵐ ω ∂φ.P, Integrable (fun σ => Real.exp (E ω σ)) G

variable {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] (e : Energy φ G)

namespace Energy
omit [SigmaFinite G] [NeZero G]

theorem zero (ω : Ω) (t : T) (σ : S) : e.D 0 ω t σ = 0 := by
  have := e.step 0 t ω σ
  rw [φ.still] at this; linarith

theorem bound (ω : Ω) (t : T) (σ : S) {ε : ℝ} (h : |ε| ≤ 2) : |e.D ε ω t σ| ≤ e.rate * |ε| := by
  simpa [e.zero] using e.lip ω t σ ε 0 h (by norm_num)

theorem rate_nonneg [Nonempty Ω] [Nonempty T] [Nonempty S] : 0 ≤ e.rate := by
  have := (abs_nonneg _).trans (e.bound (Classical.arbitrary Ω) (Classical.arbitrary T) (Classical.arbitrary S) (ε := 1) (by norm_num))
  simpa using this

theorem slope (ω : Ω) (t : T) (σ : S) : |e.D' ω t σ| ≤ e.rate := by
  have h := (e.der ω t σ).le_of_lip' (C := e.rate) (by
    have := (abs_nonneg _).trans (e.bound ω t σ (ε := 1) (by norm_num)); simpa using this) (by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with ε hε
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact e.lip ω t σ ε 0 (by linarith) (by norm_num))
  rwa [Real.norm_eq_abs] at h

/-- The normalizer. -/
def Z (ω : Ω) : ℝ := ∫ σ, Real.exp (e.E ω σ) ∂G

/-- The Gibbs measure. -/
def gibbs (ω : Ω) : Measure S := G.tilted (e.E ω)

/-- The average of the change of the weight. -/
def I (ε : ℝ) (q : Ω × T) : ℝ := ∫ σ, Real.exp (e.D ε q.1 q.2 σ) ∂e.gibbs q.1

/-- The average of the derivative. -/
def J (q : Ω × T) : ℝ := ∫ σ, e.D' q.1 q.2 σ ∂e.gibbs q.1

theorem E_meas (ω : Ω) : Measurable (e.E ω) := e.meas.comp measurable_prodMk_left

theorem D_at (ε : ℝ) (q : Ω × T) : Measurable (e.D ε q.1 q.2) := (e.D_meas ε).comp (measurable_prodMk_left (x := q))

theorem D'_at (q : Ω × T) : Measurable (e.D' q.1 q.2) := e.D'_meas.comp (measurable_prodMk_left (x := q))

section
variable [SigmaFinite G]

theorem Z_meas : Measurable e.Z := (e.meas.exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable

omit [SigmaFinite G] in
theorem ave (f : S → ℝ) (ω : Ω) : ∫ σ, f σ ∂e.gibbs ω = (∫ σ, Real.exp (e.E ω σ) * f σ ∂G) / e.Z ω := by
  rw [gibbs, integral_tilted]
  simp_rw [smul_eq_mul, div_mul_eq_mul_div]
  rw [integral_div]; rfl

theorem I_meas (ε : ℝ) : Measurable (e.I ε) := by
  have h : e.I ε = fun q => (∫ σ, Real.exp (e.E q.1 σ) * Real.exp (e.D ε q.1 q.2 σ) ∂G) / e.Z q.1 := funext fun q => e.ave _ _
  rw [h]
  have m : Measurable fun p : (Ω × T) × S => Real.exp (e.E p.1.1 p.2) * Real.exp (e.D ε p.1.1 p.1.2 p.2) :=
    (e.meas.comp (measurable_fst.fst.prodMk measurable_snd)).exp.mul (e.D_meas ε).exp
  exact (m.stronglyMeasurable.integral_prod_right (ν := G)).measurable.div (e.Z_meas.comp measurable_fst)

theorem J_meas : Measurable e.J := by
  have h : e.J = fun q => (∫ σ, Real.exp (e.E q.1 σ) * e.D' q.1 q.2 σ ∂G) / e.Z q.1 := funext fun q => e.ave _ _
  rw [h]
  have m : Measurable fun p : (Ω × T) × S => Real.exp (e.E p.1.1 p.2) * e.D' p.1.1 p.1.2 p.2 :=
    (e.meas.comp (measurable_fst.fst.prodMk measurable_snd)).exp.mul e.D'_meas
  exact (m.stronglyMeasurable.integral_prod_right (ν := G)).measurable.div (e.Z_meas.comp measurable_fst)
end

/-- The disorder where the Gibbs measure exists. -/
def Fine (ω : Ω) : Prop := Integrable (fun σ => Real.exp (e.E ω σ)) G

variable [NeZero G] {ω : Ω}

theorem Fine.prob (h : e.Fine ω) : IsProbabilityMeasure (e.gibbs ω) := isProbabilityMeasure_tilted h

theorem Fine.Z_pos (h : e.Fine ω) : 0 < e.Z ω := integral_exp_pos h

theorem Fine.D_int (h : e.Fine ω) (t : T) {ε : ℝ} (hε : |ε| ≤ 2) : Integrable (fun σ => Real.exp (e.D ε ω t σ)) (e.gibbs ω) := by
  have := h.prob
  refine Integrable.of_bound ((e.D_at ε (ω, t)).exp.aestronglyMeasurable) (Real.exp (e.rate * |ε|)) (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (e.bound ω t σ hε))

theorem Fine.I_pos (h : e.Fine ω) (t : T) {ε : ℝ} (hε : |ε| ≤ 2) : 0 < e.I ε (ω, t) := by
  have := h.prob
  exact integral_exp_pos (h.D_int e t hε)

/-- The logarithm of the average weight is Lipschitz in the shift. -/
theorem Fine.I_lip (h : e.Fine ω) (t : T) {ε ε' : ℝ} (hε : |ε| ≤ 2) (hε' : |ε'| ≤ 2) :
    |Real.log (e.I ε (ω, t)) - Real.log (e.I ε' (ω, t))| ≤ e.rate * |ε - ε'| := by
  have := h.prob
  have key {a b : ℝ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) : Real.log (e.I a (ω, t)) ≤ e.rate * |a - b| + Real.log (e.I b (ω, t)) := by
    rw [← Real.log_exp (e.rate * |a - b|), ← Real.log_mul (Real.exp_pos _).ne' (h.I_pos e t hb).ne']
    refine Real.log_le_log (h.I_pos e t ha) ?_
    simp only [I]
    rw [← integral_const_mul]
    refine integral_mono (h.D_int e t ha) ((h.D_int e t hb).const_mul _) fun σ => ?_
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (e.lip ω t σ a b ha hb)).2])
  rw [abs_le]
  have h1 := key hε hε'
  have h2 := key hε' hε
  rw [abs_sub_comm] at h2
  constructor <;> linarith

theorem Fine.I_zero (h : e.Fine ω) (t : T) : e.I 0 (ω, t) = 1 := by
  have := h.prob
  simp [I, e.zero]

theorem Fine.I_der (h : e.Fine ω) (t : T) : HasDerivAt (fun ε => e.I ε (ω, t)) (e.J (ω, t)) 0 := by
  have := h.prob
  have hr : 0 ≤ e.rate := by
    have : Nonempty S := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
    have : Nonempty Ω := ⟨ω⟩
    have : Nonempty T := ⟨t⟩
    exact e.rate_nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_lip (F := fun ε σ => Real.exp (e.D ε ω t σ)) (F' := fun σ => e.D' ω t σ) (x₀ := 0)
    (bound := fun _ => Real.exp e.rate * e.rate) (Metric.ball_mem_nhds (0:ℝ) one_pos)
    (Eventually.of_forall fun ε => (e.D_at ε (ω, t)).exp.aestronglyMeasurable) (h.D_int e t (by norm_num))
    (e.D'_at (ω, t)).aestronglyMeasurable (Eventually.of_forall fun σ => ?_) (integrable_const _) (Eventually.of_forall fun σ => ?_)).2
  · refine LipschitzOnWith.of_dist_le_mul fun ε hε ε' hε' => ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε hε'
    rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (mul_nonneg (Real.exp_pos e.rate).le hr)]
    have b1 {a : ℝ} (ha : |a| < 1) : e.D a ω t σ ≤ e.rate := by
      refine (le_abs_self _).trans ((e.bound ω t σ (by linarith)).trans (mul_le_of_le_one_right hr ha.le))
    refine (exp_sub_le (b1 hε) (b1 hε')).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (e.lip ω t σ ε ε' (by linarith) (by linarith)) (Real.exp_pos _).le
  · have := (e.der ω t σ).exp
    simpa [e.zero] using this
where
  exp_sub_le {a b c : ℝ} (ha : a ≤ c) (hb : b ≤ c) : |Real.exp a - Real.exp b| ≤ Real.exp c * |a - b| := by
    have key {x y : ℝ} (hx : x ≤ c) (hxy : y ≤ x) : Real.exp x - Real.exp y ≤ Real.exp c * (x - y) := by
      have h1 := Real.add_one_le_exp (y - x)
      have h2 : Real.exp y = Real.exp x * Real.exp (y - x) := by rw [← Real.exp_add]; ring_nf
      have h3 := Real.exp_le_exp.mpr hx
      have h4 := Real.exp_pos x
      nlinarith [sub_nonneg.mpr hxy]
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact key ha h
    · rw [abs_sub_comm, abs_sub_comm a, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)), abs_of_nonneg (sub_nonneg.mpr h)]
      exact key hb h
end Energy
end Projection.Gibbs
#print axioms Projection.Gibbs.Energy.Fine.I_lip
#print axioms Projection.Gibbs.Energy.Fine.I_der
