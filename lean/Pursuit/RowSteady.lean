import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
/-! **Bounded differences.** A function of independent inputs that changes by at most `c` when one input
is replaced is close to its mean. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {Y : Type} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- Replacing one input changes the value by at most `c`. -/
def Steady {M : ℕ} (c : ℝ) (f : (Fin M → Y) → ℝ) : Prop := ∀ x i y, |f (Function.update x i y) - f x| ≤ c

omit [MeasurableSpace Y] in
theorem Steady.tail {M : ℕ} {c : ℝ} {f : (Fin (M + 1) → Y) → ℝ} (h : Steady c f) (y : Y) : Steady c fun x => f (Fin.cons y x) := fun x i z => by
  have := h (Fin.cons y x) i.succ z
  rwa [← Fin.cons_update] at this

omit [MeasurableSpace Y] in
theorem Steady.head {M : ℕ} {c : ℝ} {f : (Fin (M + 1) → Y) → ℝ} (h : Steady c f) (x : Fin M → Y) (y z : Y) :
    |f (Fin.cons z x) - f (Fin.cons y x)| ≤ c := by
  have := h (Fin.cons y x) 0 z
  rwa [Fin.update_cons_zero] at this

omit [MeasurableSpace Y] in
theorem Steady.bdd {M : ℕ} {c : ℝ} {f : (Fin M → Y) → ℝ} (h : Steady c f) (x x' : Fin M → Y) : |f x - f x'| ≤ M * c := by
  induction M with
  | zero => rw [Subsingleton.elim x x']; simp
  | succ M ih =>
    have a := ih (h.tail (x 0)) (Fin.tail x) (Fin.tail x')
    have b := h.head (Fin.tail x') (x' 0) (x 0)
    rw [Fin.cons_self_tail] at a b
    have : f x - f x' = (f x - f (Fin.cons (x 0) (Fin.tail x'))) + (f (Fin.cons (x 0) (Fin.tail x')) - f x') := by ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    push_cast; linarith

theorem cons_law (M : ℕ) : MeasurePreserving (fun z : Y × (Fin M → Y) => (Fin.cons z.1 z.2 : Fin (M + 1) → Y))
    (μ.prod (Measure.pi fun _ => μ)) (Measure.pi fun _ => μ) := by
  have := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) => μ) 0).symm
  convert this using 2 with z
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl

/-- **Exponential moments.** -/
theorem Steady.moment {M : ℕ} {c : ℝ} {f : (Fin M → Y) → ℝ} (h : Steady c f) (m : Measurable f) (t : ℝ) :
    ∫ x, Real.exp (t * (f x - ∫ x', f x' ∂(Measure.pi fun _ => μ))) ∂(Measure.pi fun _ => μ) ≤ Real.exp (M * (c ^ 2 * t ^ 2 / 2)) := by
  induction M with
  | zero =>
    have (x x' : Fin 0 → Y) : f x = f x' := congrArg f (Subsingleton.elim _ _)
    have e (x : Fin 0 → Y) : f x - ∫ x', f x' ∂(Measure.pi fun _ : Fin 0 => μ) = 0 := by
      rw [integral_congr_ae (g := fun _ => f x) (Eventually.of_forall fun x' => this x' x)]; simp
    simp [e]
  | succ M ih =>
    set P : Measure (Fin M → Y) := Measure.pi fun _ => μ with hP
    obtain ⟨x0⟩ : Nonempty (Fin (M + 1) → Y) := by
      have : Nonempty Y := μ.nonempty_of_neZero
      infer_instance
    have mc : Measurable fun z : Y × (Fin M → Y) => f (Fin.cons z.1 z.2) := m.comp (cons_law (μ := μ) M).measurable
    have B (x) : |f x| ≤ |f x0| + (M + 1 : ℕ) * c := by
      have := h.bdd x x0
      have q := abs_sub_abs_le_abs_sub (f x) (f x0)
      linarith
    set C := |f x0| + (M + 1 : ℕ) * c with hC
    have ic : Integrable (fun z : Y × (Fin M → Y) => f (Fin.cons z.1 z.2)) (μ.prod P) :=
      Integrable.of_bound mc.aestronglyMeasurable C (Eventually.of_forall fun z => B _)
    have ip (y : Y) : Integrable (fun x : Fin M → Y => f (Fin.cons y x)) P :=
      Integrable.of_bound (mc.comp measurable_prodMk_left).aestronglyMeasurable C (Eventually.of_forall fun z => B _)
    set g : Y → ℝ := fun y => ∫ x, f (Fin.cons y x) ∂P with hg
    have gm : Measurable g := (mc.stronglyMeasurable.integral_prod_right (ν := P)).measurable
    have total : ∫ x', f x' ∂(Measure.pi fun _ : Fin (M + 1) => μ) = ∫ y, g y ∂μ := by
      rw [← (cons_law (μ := μ) M).map_eq, integral_map (cons_law (μ := μ) M).measurable.aemeasurable m.aestronglyMeasurable, integral_prod _ ic]
    have gd (y z : Y) : |g z - g y| ≤ c := by
      rw [hg, ← integral_sub (ip z) (ip y)]
      have : ‖∫ x, (f (Fin.cons z x) - f (Fin.cons y x)) ∂P‖ ≤ c * P.real univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => h.head x y z)
      simpa using this
    obtain ⟨y0⟩ : Nonempty Y := μ.nonempty_of_neZero
    have c0 : 0 ≤ c := (abs_nonneg _).trans (gd y0 y0)
    have hoeff := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (X := g) (a := g y0 - c) (b := g y0 + c) gm.aemeasurable
      (Eventually.of_forall fun y => by have := abs_le.mp (gd y0 y); constructor <;> linarith)).mgf_le t
    have par : (((‖g y0 + c - (g y0 - c)‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = c ^ 2 := by
      push_cast
      rw [Real.norm_eq_abs, show g y0 + c - (g y0 - c) = 2 * c by ring, abs_of_nonneg (by linarith)]; ring
    rw [par, mgf] at hoeff
    rw [← (cons_law (μ := μ) M).map_eq, integral_map (cons_law (μ := μ) M).measurable.aemeasurable (by fun_prop), (cons_law (μ := μ) M).map_eq, total]
    set e := ∫ y, g y ∂μ with he
    have ie : Integrable (fun z : Y × (Fin M → Y) => Real.exp (t * (f (Fin.cons z.1 z.2) - e))) (μ.prod P) := by
      refine Integrable.of_bound ((mc.sub_const e).const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * (C + |e|))) (Eventually.of_forall fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (B _) _)) (abs_nonneg _)
    rw [integral_prod _ ie]
    have inner (y : Y) : ∫ x, Real.exp (t * (f (Fin.cons y x) - e)) ∂P ≤ Real.exp (M * (c ^ 2 * t ^ 2 / 2)) * Real.exp (t * (g y - e)) := by
      have q := ih (h.tail y) (mc.comp measurable_prodMk_left)
      have s (x : Fin M → Y) : Real.exp (t * (f (Fin.cons y x) - e)) = Real.exp (t * (f (Fin.cons y x) - g y)) * Real.exp (t * (g y - e)) := by
        rw [← Real.exp_add]; congr 1; ring
      simp_rw [s]
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right q (Real.exp_pos _).le
    have ig : Integrable (fun y => Real.exp (t * (g y - e))) μ := by
      have gb (y) : |g y| ≤ |g y0| + c := by have := abs_sub_abs_le_abs_sub (g y) (g y0); have := gd y0 y; linarith
      refine Integrable.of_bound ((gm.sub_const e).const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * (|g y0| + c + |e|))) (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add_left (gb _) _)) (abs_nonneg _)
    refine (integral_mono ie.integral_prod_left (ig.const_mul _) inner).trans ?_
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hoeff (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr (le_of_eq ?_)
    push_cast; ring

/-- A bound on the exponential moments gives a bound on the mean size. -/
theorem size_of_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {K : ℝ} (hK : 0 < K) (m : AEStronglyMeasurable X P)
    (hi : ∀ t, Integrable (fun ω => Real.exp (t * X ω)) P) (h : ∀ t, ∫ ω, Real.exp (t * X ω) ∂P ≤ Real.exp (K ^ 2 * t ^ 2 / 2)) :
    Integrable X P ∧ ∫ ω, |X ω| ∂P ≤ 3 * K := by
  have pt (ω : Ω) : |X ω| ≤ K * (Real.exp (K⁻¹ * X ω) + Real.exp (-K⁻¹ * X ω) - 1) := by
    have key (y : ℝ) : |y| ≤ Real.exp y + Real.exp (-y) - 1 := by
      have a := Real.add_one_le_exp y
      have b := Real.add_one_le_exp (-y)
      have a' := (Real.exp_pos y).le
      have b' := (Real.exp_pos (-y)).le
      rcases abs_cases y with ⟨q, r⟩ | ⟨q, r⟩ <;> rw [q] <;> linarith
    have k := key (K⁻¹ * X ω)
    rw [show -(K⁻¹ * X ω) = -K⁻¹ * X ω by ring] at k
    calc |X ω| = K * |K⁻¹ * X ω| := by rw [abs_mul, abs_of_pos (inv_pos.mpr hK), ← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left k hK.le
  have i : Integrable (fun ω => K * (Real.exp (K⁻¹ * X ω) + Real.exp (-K⁻¹ * X ω) - 1)) P := (((hi _).add (hi _)).sub (integrable_const 1)).const_mul K
  have iX : Integrable X P := i.mono' m (Eventually.of_forall pt)
  refine ⟨iX, (integral_mono iX.abs i pt).trans ?_⟩
  have i2 : Integrable (fun ω => Real.exp (K⁻¹ * X ω) + Real.exp (-K⁻¹ * X ω)) P := (hi _).add (hi _)
  rw [integral_const_mul, integral_sub i2 (integrable_const 1), integral_add (hi _) (hi _), integral_const, probReal_univ, one_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hK.le
  have a := h K⁻¹
  have b := h (-K⁻¹)
  have c : K ^ 2 * K⁻¹ ^ 2 / 2 = 1 / 2 := by field_simp
  have c' : K ^ 2 * (-K⁻¹) ^ 2 / 2 = 1 / 2 := by rw [neg_sq, c]
  rw [c] at a
  rw [c'] at b
  have e : Real.exp (1 / 2) ≤ 2 := by
    have := Real.exp_one_lt_three
    have q : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (1 / 2)]
  linarith

/-- **The mean distance from the mean.** -/
theorem Steady.dist {M : ℕ} (hM : 0 < M) {c : ℝ} (hc : 0 < c) {f : (Fin M → Y) → ℝ} (h : Steady c f) (m : Measurable f) :
    ∫ x, |f x - ∫ x', f x' ∂(Measure.pi fun _ => μ)| ∂(Measure.pi fun _ => μ) ≤ 3 * (c * √M) := by
  have sM : 0 < √(M:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hM)
  obtain ⟨x0⟩ : Nonempty (Fin M → Y) := by
    have : Nonempty Y := μ.nonempty_of_neZero
    infer_instance
  set e := ∫ x', f x' ∂(Measure.pi fun _ : Fin M => μ)
  refine (size_of_moment (X := fun x => f x - e) (mul_pos hc sM) (m.sub_const _).aestronglyMeasurable (fun t => ?_) fun t => (h.moment m t).trans (le_of_eq ?_)).2
  · refine Integrable.of_bound ((m.sub_const e).const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * (|f x0| + M * c + |e|))) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    have := h.bdd x x0
    have q := abs_sub_abs_le_abs_sub (f x) (f x0)
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (abs_nonneg _)
  · rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg M)]; congr 1; ring
end Projection.Gibbs
#print axioms Projection.Gibbs.Steady.moment
#print axioms Projection.Gibbs.Steady.dist
