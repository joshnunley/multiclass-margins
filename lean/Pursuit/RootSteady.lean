import Pursuit.RowSteady
import Pursuit.GaussConc
import Pursuit.SwayMean
/-! **Concentration of the log normalizer on the tree.** The value at the root depends on bounded
rows and on a Gaussian vector. Its distance from its mean is of the order of the square root of the
dimension. The masses of the tree add a fixed amount. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Observation Projection.Law
variable {X P U : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

theorem up_le_add {s : ℝ} {g g' : X → ℝ} (h : FiniteStep s κ g) (h' : FiniteStep s κ g') {c : ℝ} (hc : ∀ x, g x ≤ g' x + c) :
    up s κ g ≤ up s κ g' + c := by
  have p := h.Z_pos
  have p' := h'.Z_pos
  have e : Z s κ g ≤ Real.exp (s * c) * Z s κ g' := by
    unfold Z
    rw [← integral_const_mul]
    refine integral_mono h.fin (h'.fin.const_mul _) fun x => ?_
    simp only
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hc x]) h.pos.le)
  have l := Real.log_le_log p e
  rw [Real.log_mul (Real.exp_pos _).ne' p'.ne', Real.log_exp] at l
  unfold up
  rw [div_le_iff₀ h.pos, add_mul, div_mul_cancel₀ _ h.pos.ne']
  linarith

/-- The recursion does not increase a uniform distance. -/
theorem value_close (h : Light κ b) (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) {P : Type} [MeasurableSpace P] {a : P → ℝ}
    {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) {p p' : P} {c : ℝ} (hc : ∀ x, |f (p, x) - f (p', x)| ≤ c) :
    |value κ k s f p - value κ k s f p'| ≤ c := by
  induction k generalizing P with
  | zero => exact hc _
  | succ k ih =>
    have q (x : X) := ih (Fin.tail s) (fun i => hs _) hf.shift (p := (p, x)) (p' := (p', x)) fun z => hc _
    have st (p : P) : FiniteStep (s 0) κ fun x => value κ k (Fin.tail s) (shift f) (p, x) := hf.shift.finite h (fun i => hs _) (hs 0) p
    refine abs_le.mpr ⟨?_, ?_⟩
    · have := up_le_add (st p') (st p) (c := c) fun x => by have := (abs_le.mp (q x)).1; linarith
      simp only [value]; linarith
    · have := up_le_add (st p) (st p') (c := c) fun x => by have := (abs_le.mp (q x)).2; linarith
      simp only [value]; linarith

variable {k : ℕ} {s : Fin k → ℝ} {ρ : Measure U} [IsProbabilityMeasure ρ] {a : P → ℝ} {H : P × (Fin k → X) → U → ℝ}

theorem Load.pool_close (h : Load b a H) {z z' : P × (Fin k → X)} {c : ℝ} (hc : ∀ u, |H z u - H z' u| ≤ c) : |pool ρ H z - pool ρ H z'| ≤ c := by
  have one (z z' : P × (Fin k → X)) (hc : ∀ u, H z u ≤ H z' u + c) : pool ρ H z ≤ pool ρ H z' + c := by
    have e : ∫ u, Real.exp (H z u) ∂ρ ≤ Real.exp c * ∫ u, Real.exp (H z' u) ∂ρ := by
      rw [← integral_const_mul]
      refine integral_mono (h.int z) ((h.int z').const_mul _) fun u => ?_
      simp only
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hc u])
    have l := Real.log_le_log (integral_exp_pos (h.int z)) e
    rw [Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos (h.int z')).ne', Real.log_exp] at l
    unfold pool; linarith
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := one z' z fun u => by have := (abs_le.mp (hc u)).1; linarith
    linarith
  · have := one z z' fun u => by have := (abs_le.mp (hc u)).2; linarith
    linarith

/-- The value at the root moves by at most the largest change of the energy. -/
theorem root_close (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) {p p' : P} {c : ℝ} (hc : ∀ x u, |H (p, x) u - H (p', x) u| ≤ c) :
    |root κ s ρ H p - root κ s ρ H p'| ≤ c :=
  value_close hb k s hs h.tame fun x => h.pool_close (hc x)

/-- The Euclidean length of a finite list of coordinates. -/
def len {κ : Type} [Fintype κ] (x : κ → ℝ) : ℝ := √(∑ i, x i ^ 2)

theorem len_eq {κ : Type} [Fintype κ] (x : κ → ℝ) : len x = ‖toLp 2 x‖ := by rw [EuclideanSpace.norm_eq, len]; simp

/-- **Rows and a Gaussian vector.** -/
theorem steady_mix {Y κ' : Type} [MeasurableSpace Y] [Fintype κ'] {ν : Measure Y} [IsProbabilityMeasure ν] {M : ℕ} (hM : 0 < M)
    {f : (Fin M → Y) × (κ' → ℝ) → ℝ} (m : Measurable f) {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (h1 : ∀ ξ, Steady c fun y => f (y, ξ)) (h2 : ∀ y ξ ξ', |f (y, ξ) - f (y, ξ')| ≤ L * len (ξ - ξ')) :
    let Q := (Measure.pi fun _ : Fin M => ν).prod (Measure.pi fun _ : κ' => gaussianReal 0 1)
    Integrable f Q ∧ ∫ z, |f z - ∫ z', f z' ∂Q| ∂Q ≤ 3 * (c * √M) + 6 * L := by
  intro Q
  set γ : Measure (κ' → ℝ) := Measure.pi fun _ => gaussianReal 0 1 with hγ
  set μ : Measure (Fin M → Y) := Measure.pi fun _ => ν with hμ
  obtain ⟨y0⟩ : Nonempty (Fin M → Y) := μ.nonempty_of_neZero
  -- the Gaussian part at fixed rows
  have gauss (y : Fin M → Y) : Integrable (fun ξ => f (y, ξ)) γ ∧ ∫ ξ, |f (y, ξ) - ∫ ξ', f (y, ξ') ∂γ| ∂γ ≤ 6 * L := by
    have mt : MeasurePreserving (toLp 2 : (κ' → ℝ) → EuclideanSpace ℝ κ') γ (stdGaussian (EuclideanSpace ℝ κ')) :=
      ⟨by fun_prop, map_pi_eq_stdGaussian⟩
    set g : EuclideanSpace ℝ κ' → ℝ := fun x => f (y, ofLp x) with hg
    have lip : LipschitzWith L.toNNReal g := LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.dist_eq, Real.coe_toNNReal _ hL.le, dist_eq_norm]
      have := h2 y (ofLp x) (ofLp x')
      rwa [len_eq, toLp_sub, toLp_ofLp, toLp_ofLp] at this
    have i0 := lipschitz_integrable lip
    have co := gaussian_concentration lip
    have mg : AEStronglyMeasurable (fun x => g x - ∫ x', g x' ∂stdGaussian (EuclideanSpace ℝ κ')) (stdGaussian (EuclideanSpace ℝ κ')) := by
      have := lip.continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    have r := size_of_moment (K := 2 * L) (by linarith) mg co.integrable_exp_mul fun t => (co.mgf_le t).trans (Real.exp_le_exp.mpr ?_)
    · have e : ∫ ξ', f (y, ξ') ∂γ = ∫ x', g x' ∂stdGaussian (EuclideanSpace ℝ κ') := by
        rw [← mt.map_eq, integral_map mt.measurable.aemeasurable lip.continuous.aestronglyMeasurable]
      refine ⟨mt.integrable_comp_of_integrable i0, ?_⟩
      rw [e]
      have q := r.2
      rw [← mt.map_eq, integral_map mt.measurable.aemeasurable (by have := lip.continuous; exact Continuous.aestronglyMeasurable (by fun_prop)), mt.map_eq] at q
      exact q.trans (by linarith)
    · rw [NNReal.coe_mul, NNReal.coe_pow, Real.coe_toNNReal _ hL.le, Real.coe_toNNReal _ (by positivity)]
      have : Real.pi ^ 2 / 4 ≤ 4 := by nlinarith [Real.pi_pos, Real.pi_le_four]
      have q : 0 ≤ L ^ 2 * t ^ 2 / 2 := by positivity
      nlinarith
  set g : (Fin M → Y) → ℝ := fun y => ∫ ξ, f (y, ξ) ∂γ with hg
  have gm : Measurable g := (StronglyMeasurable.integral_prod_right (f := fun y ξ => f (y, ξ)) (ν := γ) m.stronglyMeasurable).measurable
  have gs : Steady c g := fun y i z => by
    rw [hg, ← integral_sub (gauss _).1 (gauss _).1]
    have : ‖∫ ξ, (f (Function.update y i z, ξ) - f (y, ξ)) ∂γ‖ ≤ c * γ.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall fun ξ => h1 ξ y i z)
    simpa using this
  have rows := gs.dist (μ := ν) hM hc gm
  have fi : Integrable f Q := by
    refine (integrable_prod_iff m.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun y => (gauss y).1, ?_⟩
    have mn : Measurable fun y => ∫ ξ, ‖f (y, ξ)‖ ∂γ := (StronglyMeasurable.integral_prod_right (f := fun y ξ => ‖f (y, ξ)‖) (ν := γ) m.norm.stronglyMeasurable).measurable
    refine Integrable.of_bound mn.aestronglyMeasurable ((∫ ξ, |f (y0, ξ)| ∂γ) + M * c) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have := integral_mono (gauss y).1.norm ((gauss y0).1.abs.add (integrable_const (M * c))) fun ξ => by
      have q := (h1 ξ).bdd y y0
      have q' := abs_sub_abs_le_abs_sub (f (y, ξ)) (f (y0, ξ))
      simp only [Real.norm_eq_abs, Pi.add_apply]; linarith
    refine this.trans (le_of_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (gauss y0).1.abs (integrable_const _)]; simp
  have tot : ∫ z', f z' ∂Q = ∫ y, g y ∂μ := integral_prod _ fi
  refine ⟨fi, ?_⟩
  rw [tot]
  set e := ∫ y, g y ∂μ with he
  have gi : Integrable g μ := fi.integral_prod_left
  have i1 : Integrable (fun z : (Fin M → Y) × (κ' → ℝ) => |f z - g z.1|) Q := (fi.sub (gi.comp_fst γ)).abs
  have i2 : Integrable (fun z : (Fin M → Y) × (κ' → ℝ) => |g z.1 - e|) Q := ((gi.sub (integrable_const e)).abs).comp_fst γ
  have step : ∫ z, |f z - e| ∂Q ≤ ∫ z, (|f z - g z.1| + |g z.1 - e|) ∂Q :=
    integral_mono (fi.sub (integrable_const e)).abs (i1.add i2) fun z => abs_sub_le _ _ _
  refine step.trans ?_
  rw [integral_add i1 i2, add_comm]
  refine add_le_add ?_ ?_
  · refine (le_of_eq ?_).trans rows
    rw [integral_fun_fst (f := fun y => |g y - e|)]; simp
  · rw [integral_prod _ i1]
    refine (integral_mono i1.integral_prod_left (integrable_const (6 * L)) fun y => (gauss y).2).trans ?_
    simp
end Projection.Gibbs
#print axioms Projection.Gibbs.root_close
#print axioms Projection.Gibbs.steady_mix
