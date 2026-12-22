import Pursuit.Perturb
import Mathlib.Probability.Moments.SubGaussian
/-! Functions with a gradient and a quadratic remainder, and one short step. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- `d` is a bounded gradient of `f`, with a quadratic remainder. -/
structure Flat (L M : ℝ) (f : Ev r → ℝ) (d : Ev r → Ev r) : Prop where
  small : ∀ x, ‖d x‖ ≤ L
  near : ∀ x y, |f (x + y) - f x - ⟪d x, y⟫| ≤ M * ‖y‖ ^ 2

theorem Flat.mono {L M L' M' : ℝ} {f : Ev r → ℝ} {d : Ev r → Ev r} (h : Flat L M f d) (hL : L ≤ L') (hM : M ≤ M') :
    Flat L' M' f d :=
  ⟨fun x => (h.small x).trans hL, fun x y => (h.near x y).trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))⟩

section Pure
variable {Ω : Type*} [MeasurableSpace Ω] {γ : Measure Ω} [IsProbabilityMeasure γ] {u v : Ω → ℝ} {m : ℝ}

theorem tilt_prob (hu : Bdd u) : IsProbabilityMeasure (γ.tilted fun g => m * u g) :=
  isProbabilityMeasure_tilted (hu.exp m).int

/-- The recursion of a sum under the tilted measure. -/
theorem lm_sum (hu : Bdd u) (hv : Bdd v) : lm m γ (fun g => u g + v g) = lm m γ u + lm m (γ.tilted fun g => m * u g) v := by
  by_cases h0 : m = 0
  · subst h0
    have e : (fun g : Ω => (0:ℝ) * u g) = 0 := by funext g; simp
    rw [e, tilted_zero]
    simp only [lm, if_true]
    exact integral_add hu.int hv.int
  · have := tilt_prob (γ := γ) (m := m) hu
    simp only [lm, if_neg h0]
    rw [← mul_add, ← Real.log_mul (exp_int_pos hu).ne' (exp_int_pos hv).ne', integral_tilted]
    congr 2
    have hZ := (exp_int_pos (γ := γ) (m := m) hu).ne'
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [smul_eq_mul]
    rw [mul_add, Real.exp_add]
    field_simp

/-- Lower bound by the mean. -/
theorem mean_le_lm (hm : 0 ≤ m) (hv : Bdd v) : ∫ g, v g ∂γ ≤ lm m γ v := by
  rcases hm.eq_or_lt with rfl | hm0
  · simp [lm]
  rw [lm, if_neg hm0.ne', le_inv_mul_iff₀ hm0, Real.le_log_iff_exp_le (exp_int_pos hv)]
  set e := ∫ g, v g ∂γ with he
  have h1 : ∫ g, Real.exp (m * e) * (1 + m * (v g - e)) ∂γ = Real.exp (m * e) := by
    have a : Integrable (fun g => m * (v g - e)) γ := (hv.int.sub (integrable_const _)).const_mul _
    rw [integral_const_mul, integral_add (integrable_const _) a, integral_const_mul, integral_sub hv.int (integrable_const _)]
    simp [← he]
  rw [← h1]
  refine integral_mono (((integrable_const _).add ((hv.int.sub (integrable_const _)).const_mul _)).const_mul _) (hv.exp m).int fun g => ?_
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (m * (v g - e))) (Real.exp_pos (m * e)).le
  rw [← Real.exp_add, ← mul_add, add_sub_cancel] at h2
  simp only
  rw [add_comm 1]; exact h2

/-- Upper bound by the mean and the range. -/
theorem lm_le_mean {a : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hv : Bdd v) (hB : ∀ g, |v g| ≤ a) :
    lm m γ v ≤ ∫ g, v g ∂γ + m * a ^ 2 / 2 := by
  rcases hm.eq_or_lt with rfl | hm0
  · simp [lm]
  have h1 := hasSubgaussianMGF_of_mem_Icc (μ := γ) (X := v) (a := -a) (b := a) hv.1.aemeasurable
    (Eventually.of_forall fun g => abs_le.mp (hB g))
  have h2 := h1.mgf_le m
  have e1 : (((‖a - -a‖₊ / 2) ^ 2 : NNReal) : ℝ) = a ^ 2 := by
    push_cast
    rw [Real.norm_of_nonneg (by linarith)]; ring
  rw [e1, mgf] at h2
  have h3 : ∫ g, Real.exp (m * v g) ∂γ = Real.exp (m * ∫ g, v g ∂γ) * ∫ g, Real.exp (m * (v g - ∫ g, v g ∂γ)) ∂γ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [← Real.exp_add]; congr 1; ring
  rw [lm, if_neg hm0.ne', inv_mul_le_iff₀ hm0, Real.log_le_iff_le_exp (exp_int_pos hv), h3]
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [← Real.exp_add]; congr 1; ring
end Pure

/-- Gradient of a recursion step. -/
def stepGrad (m : ℝ) (γ : Measure (Ev r)) (f : Ev r → ℝ) (d : Ev r → Ev r) (x : Ev r) : Ev r :=
  ∫ g, d (x + g) ∂(γ.tilted fun g => m * f (x + g))

theorem Flat.step {L M m : ℝ} {γ : Measure (Ev r)} [IsProbabilityMeasure γ] {f : Ev r → ℝ} {d : Ev r → Ev r}
    (h : Flat L M f d) (hm : 0 ≤ m) (hf : ∀ x, Bdd fun g => f (x + g)) (hd : Measurable d) :
    Flat L (M + m * L ^ 2 / 2) (fun x => lm m γ fun g => f (x + g)) (stepGrad m γ f d) := by
  have hL : 0 ≤ L := (norm_nonneg _).trans (h.small 0)
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have := tilt_prob (γ := γ) (m := m) (hf x)
    have h1 := norm_integral_le_of_norm_le_const (μ := γ.tilted fun g => m * f (x + g))
      (Eventually.of_forall fun g => h.small (x + g))
    simpa [stepGrad] using h1
  · have := tilt_prob (γ := γ) (m := m) (hf x)
    set τ := γ.tilted fun g => m * f (x + g) with hτ
    have hΔ : Bdd fun g => f (x + y + g) - f (x + g) := (hf (x + y)).sub (hf x)
    have e1 : lm m γ (fun g => f (x + y + g)) = lm m γ (fun g => f (x + g)) + lm m τ fun g => f (x + y + g) - f (x + g) := by
      rw [← lm_sum (hf x) hΔ]
      congr 1; funext g; ring
    have hdm : Measurable fun g => d (x + g) := hd.comp (measurable_const_add x)
    have hI : Integrable (fun g => d (x + g)) τ :=
      Integrable.of_bound hdm.aestronglyMeasurable L (Eventually.of_forall fun g => h.small _)
    have hlb : ∀ g, |⟪d (x + g), y⟫| ≤ L * ‖y‖ := fun g =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (h.small _) (norm_nonneg _))
    have hl : Bdd fun g => ⟪d (x + g), y⟫ := ⟨by fun_prop, L * ‖y‖, hlb⟩
    have e2 : ∫ g, ⟪d (x + g), y⟫ ∂τ = ⟪stepGrad m γ f d x, y⟫ := by
      have := integral_inner (𝕜 := ℝ) hI y
      simp_rw [real_inner_comm y] at this ⊢
      exact this
    have hn (g) := h.near (x + g) y
    have e3 (g : Ev r) : x + g + y = x + y + g := by abel
    simp only [e3] at hn
    have u1 : lm m τ (fun g => f (x + y + g) - f (x + g)) ≤ lm m τ (fun g => ⟪d (x + g), y⟫) + M * ‖y‖ ^ 2 :=
      lm_le hm hΔ hl fun g => by have := (abs_le.mp (hn g)).2; linarith
    have u2 : lm m τ (fun g => ⟪d (x + g), y⟫) ≤ lm m τ (fun g => f (x + y + g) - f (x + g)) + M * ‖y‖ ^ 2 :=
      lm_le hm hl hΔ fun g => by have := (abs_le.mp (hn g)).1; linarith
    have u3 := lm_le_mean (γ := τ) hm (by positivity) hl hlb
    have u4 := mean_le_lm (γ := τ) hm hl
    rw [e2] at u3 u4
    have hp : 0 ≤ m * L ^ 2 / 2 * ‖y‖ ^ 2 := by positivity
    have e4 : m * (L * ‖y‖) ^ 2 / 2 = m * L ^ 2 / 2 * ‖y‖ ^ 2 := by ring
    rw [e4] at u3
    rw [e1, add_sub_cancel_left, abs_le, add_mul]
    constructor <;> linarith

theorem stepGrad_meas {A : Type*} [MeasurableSpace A] {m : ℝ} {γ : Measure (Ev r)} [IsProbabilityMeasure γ] {f : A → Ev r → ℝ}
    {d : A → Ev r → Ev r} (hf : Measurable (Function.uncurry f)) (hd : Measurable (Function.uncurry d)) :
    Measurable (Function.uncurry fun a x => stepGrad m γ (f a) (d a) x) := by
  unfold stepGrad
  simp_rw [integral_tilted]
  have h1 : Measurable (Function.uncurry fun (p : A × Ev r) (g : Ev r) => Real.exp (m * f p.1 (p.2 + g))) :=
    Real.measurable_exp.comp (measurable_const.mul (hf.comp (f := fun q : (A × Ev r) × Ev r => (q.1.1, q.1.2 + q.2)) (by fun_prop)))
  have h2 : Measurable fun p : A × Ev r => ∫ g, Real.exp (m * f p.1 (p.2 + g)) ∂γ :=
    (h1.stronglyMeasurable.integral_prod_right (ν := γ)).measurable
  have h3 : Measurable (Function.uncurry fun (p : A × Ev r) (g : Ev r) =>
      (Real.exp (m * f p.1 (p.2 + g)) / ∫ g, Real.exp (m * f p.1 (p.2 + g)) ∂γ) • d p.1 (p.2 + g)) :=
    (h1.div (h2.comp measurable_fst)).smul (hd.comp (f := fun q : (A × Ev r) × Ev r => (q.1.1, q.1.2 + q.2)) (by fun_prop))
  exact (h3.stronglyMeasurable.integral_prod_right (ν := γ)).measurable

/-- Shift of a standard Gaussian as a density. -/
theorem std_shift {φ : Ev r → ℝ} (hφ : Measurable φ) (h : Ev r) :
    ∫ x, φ (x + h) ∂(stdGaussian (Ev r)) = ∫ x, Real.exp (⟪x, h⟫ - ‖h‖ ^ 2 / 2) * φ x ∂(stdGaussian (Ev r)) := by
  have h1 : ∫ x, φ x ∂((stdGaussian (Ev r)).tilted fun x => ⟪x, h⟫) = ∫ x, φ (x + h) ∂(stdGaussian (Ev r)) := by
    rw [std_tilt, integral_map (by fun_prop) hφ.aestronglyMeasurable]
  rw [← h1, integral_tilted, std_exp_real]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, Real.exp_sub]

/-- Moments used for the remainders. -/
theorem std_poly (k : ℕ) {c s : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ξ : Ev r => (‖ξ‖ + c) ^ k * Real.exp (s * (‖ξ‖ + c))) (stdGaussian (Ev r)) := by
  refine ((gauss_sq_int (r := r) (s := 1 / 2) (by norm_num)).const_mul (k.factorial * Real.exp ((s + 1) * c + (s + 1) ^ 2))).mono'
    (by fun_prop) (Eventually.of_forall fun ξ => ?_)
  have ht : 0 ≤ ‖ξ‖ + c := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (‖ξ‖ + c) ^ k ≤ k.factorial * Real.exp (‖ξ‖ + c) := by
    have := Real.pow_div_factorial_le_exp (‖ξ‖ + c) ht k
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  refine (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [sq_nonneg (‖ξ‖ / 2 - (s + 1))]

/-- Average over a small Gaussian shift. -/
def soft (σ : ℝ) (f : Ev r → ℝ) (x : Ev r) : ℝ := ∫ ξ, f (x + σ • ξ) ∂(stdGaussian (Ev r))
/-- Gradient of the average. -/
def softGrad (σ : ℝ) (f : Ev r → ℝ) (x : Ev r) : Ev r := ∫ ξ, (f (x + σ • ξ) / σ) • ξ ∂(stdGaussian (Ev r))

/-- Second order remainder of the density of a small shift. -/
theorem dens_rem {w : Ev r} (h1 : ‖w‖ ≤ 1) (ξ : Ev r) : |Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) - 1 - ⟪ξ, w⟫| ≤
    ‖w‖ ^ 2 * ((‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) + 1 / 2) := by
  set a := ⟪ξ, w⟫ - ‖w‖ ^ 2 / 2 with ha
  have b1 : |a| ≤ ‖w‖ * (‖ξ‖ + 1) := by
    have c1 := abs_real_inner_le_norm ξ w
    have c2 : |a| ≤ |⟪ξ, w⟫| + ‖w‖ ^ 2 / 2 := by
      refine (abs_sub _ _).trans (le_of_eq ?_)
      rw [abs_of_nonneg (by positivity : 0 ≤ ‖w‖ ^ 2 / 2)]
    nlinarith [norm_nonneg w]
  have b2 : |a| ≤ ‖ξ‖ + 1 := b1.trans (mul_le_of_le_one_left (by positivity) h1)
  have b3 : a ^ 2 ≤ ‖w‖ ^ 2 * (‖ξ‖ + 1) ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) b1 2
  have c1 := exp_quad a
  have c2 := Real.add_one_le_exp a
  have c3 : a ^ 2 * Real.exp |a| ≤ ‖w‖ ^ 2 * (‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) := by
    rw [one_mul]; exact mul_le_mul b3 (Real.exp_le_exp.mpr b2) (Real.exp_pos _).le (by positivity)
  have c4 : 0 ≤ ‖w‖ ^ 2 * (‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) := by positivity
  have c5 : ⟪ξ, w⟫ = a + ‖w‖ ^ 2 / 2 := by rw [ha]; ring
  have c6 : 0 ≤ ‖w‖ ^ 2 / 2 := by positivity
  rw [c5, abs_le]; constructor <;> linarith

theorem soft_near_small {B : ℝ} (hB : 0 ≤ B) {φ : Ev r → ℝ} (hm : Measurable φ) (hφ : ∀ x, |φ x| ≤ B) {w : Ev r} (h1 : ‖w‖ ≤ 1) :
    |∫ ξ, Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * φ ξ ∂(stdGaussian (Ev r)) - ∫ ξ, φ ξ ∂(stdGaussian (Ev r)) -
      ∫ ξ, φ ξ * ⟪ξ, w⟫ ∂(stdGaussian (Ev r))| ≤
        B * ‖w‖ ^ 2 * ∫ ξ : Ev r, ((‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) + 1 / 2) ∂(stdGaussian (Ev r)) := by
  set γ := stdGaussian (Ev r) with hγ
  have i2 := (std_poly (r := r) 2 (c := 1) (s := 1) zero_le_one).add (integrable_const (1/2 : ℝ))
  have hb : ∀ᵐ ξ ∂γ, ‖φ ξ‖ ≤ B := Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hφ _
  have j1 : Integrable (fun ξ : Ev r => ⟪ξ, w⟫) γ := (IsGaussian.integrable_id (μ := γ)).inner_const w
  have j2 : Integrable (fun ξ : Ev r => Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2)) γ := by
    simp_rw [Real.exp_sub]; exact (std_exp_int w).div_const _
  have k1 : Integrable φ γ := Integrable.of_bound hm.aestronglyMeasurable B hb
  have k2 : Integrable (fun ξ : Ev r => φ ξ * ⟪ξ, w⟫) γ := j1.bdd_mul hm.aestronglyMeasurable hb
  have k3 : Integrable (fun ξ : Ev r => Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * φ ξ) γ := j2.mul_bdd hm.aestronglyMeasurable hb
  have k4 : Integrable (fun ξ : Ev r => Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * φ ξ - φ ξ) γ := k3.sub k1
  rw [← integral_sub k3 k1, ← integral_sub k4 k2, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i2.const_mul (B * ‖w‖ ^ 2)) (Eventually.of_forall fun ξ => ?_)
  have e : Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * φ ξ - φ ξ - φ ξ * ⟪ξ, w⟫ = φ ξ * (Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) - 1 - ⟪ξ, w⟫) := by ring
  rw [e, Real.norm_eq_abs, abs_mul, mul_assoc]
  exact mul_le_mul (hφ _) (dens_rem h1 ξ) (abs_nonneg _) hB

theorem soft_shift {σ : ℝ} {f : Ev r → ℝ} (hf : Measurable f) (x w : Ev r) :
    soft σ f (x + σ • w) = ∫ ξ, Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * f (x + σ • ξ) ∂(stdGaussian (Ev r)) := by
  have hm : Measurable fun ξ : Ev r => f (x + σ • ξ) := hf.comp (by fun_prop)
  rw [soft, ← std_shift hm w]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [smul_add]; congr 1; abel

section Bounds
variable {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) {f : Ev r → ℝ} (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B)
include hσ hf hfB

theorem soft_dom (x ξ : Ev r) : ‖(f (x + σ • ξ) / σ) • ξ‖ ≤ B / σ * ‖ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hσ]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hfB _) hσ.le) (norm_nonneg _)

theorem softGrad_le (x : Ev r) : ‖softGrad σ f x‖ ≤ B / σ * ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) := by
  have i1 : Integrable (fun ξ : Ev r => ‖ξ‖) (stdGaussian (Ev r)) := (IsGaussian.integrable_id (μ := stdGaussian (Ev r))).norm
  unfold softGrad
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (i1.const_mul _)
    (Eventually.of_forall (soft_dom hσ hf hfB x))

theorem softGrad_inner (x w : Ev r) : ⟪softGrad σ f x, σ • w⟫ = ∫ ξ, f (x + σ • ξ) * ⟪ξ, w⟫ ∂(stdGaussian (Ev r)) := by
  have hm : Measurable fun ξ : Ev r => f (x + σ • ξ) := hf.comp (by fun_prop)
  have i1 : Integrable (fun ξ : Ev r => ‖ξ‖) (stdGaussian (Ev r)) := (IsGaussian.integrable_id (μ := stdGaussian (Ev r))).norm
  have hint : Integrable (fun ξ : Ev r => (f (x + σ • ξ) / σ) • ξ) (stdGaussian (Ev r)) :=
    (i1.const_mul (B / σ)).mono' ((hm.div_const σ).smul measurable_id).aestronglyMeasurable
      (Eventually.of_forall (soft_dom hσ hf hfB x))
  have h1 := integral_inner (𝕜 := ℝ) hint (σ • w)
  rw [softGrad, real_inner_comm, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [inner_smul_right, real_inner_smul_left, real_inner_comm]
  field_simp

include hB in
theorem soft_near_big {x w : Ev r} (h1 : 1 ≤ ‖w‖) : |soft σ f (x + σ • w) - soft σ f x - ⟪softGrad σ f x, σ • w⟫| ≤
    B * (2 + ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r))) * ‖w‖ ^ 2 := by
  have i1 : Integrable (fun ξ : Ev r => ‖ξ‖) (stdGaussian (Ev r)) := (IsGaussian.integrable_id (μ := stdGaussian (Ev r))).norm
  have he0 : 0 ≤ ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) := integral_nonneg fun _ => norm_nonneg _
  have hs1 (z : Ev r) : |soft σ f z| ≤ B := by
    have h2 := norm_integral_le_of_norm_le_const (μ := stdGaussian (Ev r)) (f := fun ξ => f (z + σ • ξ)) (C := B)
      (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hfB _)
    simpa [soft] using h2
  have hs2 : |⟪softGrad σ f x, σ • w⟫| ≤ B * (∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r))) * ‖w‖ := by
    rw [softGrad_inner hσ hf hfB, ← Real.norm_eq_abs]
    have h2 := norm_integral_le_of_norm_le (i1.const_mul (B * ‖w‖)) (f := fun ξ : Ev r => f (x + σ • ξ) * ⟪ξ, w⟫)
      (Eventually.of_forall fun ξ => by
        rw [Real.norm_eq_abs, abs_mul, mul_assoc]
        exact mul_le_mul (hfB _) ((abs_real_inner_le_norm _ _).trans (le_of_eq (mul_comm _ _))) (abs_nonneg _) hB)
    rw [integral_const_mul] at h2
    refine h2.trans (le_of_eq ?_); ring
  generalize ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) = e at *
  have h2 : ‖w‖ ≤ ‖w‖ ^ 2 := by nlinarith
  have h3 : 1 ≤ ‖w‖ ^ 2 := by nlinarith
  have h4 := (abs_sub (soft σ f (x + σ • w) - soft σ f x) ⟪softGrad σ f x, σ • w⟫).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add (hs1 _) (hs1 _))) hs2)
  have h5 : B * e * ‖w‖ ≤ B * e * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB he0)
  have h6 : 2 * B ≤ 2 * B * ‖w‖ ^ 2 := le_mul_of_one_le_right (by positivity) h3
  linarith
end Bounds

/-- **Averages over a Gaussian shift have a gradient.** -/
theorem soft_flat (r : ℕ) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 ≤ B) : ∃ L M, 0 ≤ L ∧ 0 ≤ M ∧ ∀ f : Ev r → ℝ, Measurable f → (∀ x, |f x| ≤ B) →
    Flat L M (soft σ f) (softGrad σ f) := by
  have he0 : 0 ≤ ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) := integral_nonneg fun _ => norm_nonneg _
  have hK0 : 0 ≤ ∫ ξ : Ev r, ((‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) + 1 / 2) ∂(stdGaussian (Ev r)) :=
    integral_nonneg fun _ => by positivity
  have hbig {f : Ev r → ℝ} (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B) {x w : Ev r} (h1 : 1 ≤ ‖w‖) := soft_near_big hσ hB hf hfB (x := x) h1
  have hsmall {f : Ev r → ℝ} (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B) {x w : Ev r} (h1 : ‖w‖ ≤ 1) :
      |soft σ f (x + σ • w) - soft σ f x - ⟪softGrad σ f x, σ • w⟫| ≤
        B * ‖w‖ ^ 2 * ∫ ξ : Ev r, ((‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) + 1 / 2) ∂(stdGaussian (Ev r)) := by
    have hm : Measurable fun ξ : Ev r => f (x + σ • ξ) := hf.comp (by fun_prop)
    rw [soft_shift hf, softGrad_inner hσ hf hfB]
    exact soft_near_small hB hm (fun ξ => hfB _) h1
  have hG {f : Ev r → ℝ} (hf : Measurable f) (hfB : ∀ x, |f x| ≤ B) := softGrad_le hσ hf hfB
  generalize ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) = e at *
  generalize ∫ ξ : Ev r, ((‖ξ‖ + 1) ^ 2 * Real.exp (1 * (‖ξ‖ + 1)) + 1 / 2) ∂(stdGaussian (Ev r)) = K at *
  refine ⟨B / σ * e, B * (K + 2 + e) / σ ^ 2, by positivity, by positivity, fun f hf hfB => ⟨hG hf hfB, fun x y => ?_⟩⟩
  obtain ⟨w, rfl⟩ : ∃ w, y = σ • w := ⟨σ⁻¹ • y, by rw [smul_smul, mul_inv_cancel₀ hσ.ne', one_smul]⟩
  have hwn : B * (K + 2 + e) / σ ^ 2 * ‖σ • w‖ ^ 2 = B * ‖w‖ ^ 2 * K + B * (2 + e) * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hσ.le]; field_simp; ring
  rw [hwn]
  rcases le_total ‖w‖ 1 with h1 | h1
  · exact (hsmall hf hfB h1).trans (le_add_of_nonneg_right (by positivity))
  · exact (hbig hf hfB h1).trans (le_add_of_nonneg_left (by positivity))

theorem soft_meas {A : Type*} [MeasurableSpace A] {f : A → Ev r → ℝ} (hf : Measurable (Function.uncurry f)) (σ : ℝ) :
    Measurable (Function.uncurry fun a x => soft σ (f a) x) ∧ Measurable (Function.uncurry fun a x => softGrad σ (f a) x) := by
  have h1 : Measurable (Function.uncurry fun (p : A × Ev r) (ξ : Ev r) => f p.1 (p.2 + σ • ξ)) :=
    hf.comp (f := fun q : (A × Ev r) × Ev r => (q.1.1, q.1.2 + σ • q.2)) (by fun_prop)
  constructor
  · exact (h1.stronglyMeasurable.integral_prod_right (ν := stdGaussian (Ev r))).measurable
  · have h2 : Measurable (Function.uncurry fun (p : A × Ev r) (ξ : Ev r) => (f p.1 (p.2 + σ • ξ) / σ) • ξ) :=
      (h1.div_const σ).smul measurable_snd
    exact (h2.stronglyMeasurable.integral_prod_right (ν := stdGaussian (Ev r))).measurable

theorem soft_close {L B σ : ℝ} (hσ : 0 ≤ σ) {f : Ev r → ℝ} (hf : Tame L B f) (x : Ev r) :
    |soft σ f x - f x| ≤ L * σ * ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) := by
  have i1 : Integrable (fun ξ : Ev r => ‖ξ‖) (stdGaussian (Ev r)) := (IsGaussian.integrable_id (μ := stdGaussian (Ev r))).norm
  have hb : Bdd fun ξ : Ev r => f (x + σ • ξ) := ⟨(hf.bdd_shift x).1.comp (by fun_prop), B, fun _ => hf.bdd _⟩
  have e : soft σ f x - f x = ∫ ξ, (f (x + σ • ξ) - f x) ∂(stdGaussian (Ev r)) := by
    rw [integral_sub hb.int (integrable_const _)]; simp [soft]
  rw [e, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (i1.const_mul _) (Eventually.of_forall fun ξ => ?_)
  have h1 := hf.lip (x + σ • ξ) x
  have h2 := hf.lip x (x + σ • ξ)
  rw [norm_sub_rev] at h2
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ] at h1 h2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

theorem root_std {κ b : Mt r} (hκ : κ.IsHermitian) (h : κ * κ = b) : gau b = (stdGaussian (Ev r)).map (act κ) := by
  have hb : b.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self κ
    rwa [hκ.eq, h] at this
  have h1 : gau (1 : Mt r) = stdGaussian (Ev r) := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_multivariateGaussian PosSemidef.one, charFun_stdGaussian]
    simp [← EuclideanSpace.real_norm_sq_eq, dotProduct, ← sq, neg_div]
  rw [← h1, gau_map PosSemidef.one hκ, Matrix.mul_one, h]

/-- **One short step.** The gradient is a control that nearly reaches the
logarithmic mean over a small Gaussian increment. -/
theorem short_step (r : ℕ) {Λ L M B : ℝ} (hΛ : 0 ≤ Λ) (hL : 0 ≤ L) (hM : 0 ≤ M) : ∃ K, 0 ≤ K ∧
    ∀ (m δ : ℝ) (κ b : Mt r) (f : Ev r → ℝ) (d : Ev r → Ev r), 0 ≤ m → m ≤ Λ → 0 ≤ δ → δ ≤ 1 → κ.IsHermitian → κ * κ = b →
      ‖act κ‖ ≤ δ → Measurable f → (∀ x, |f x| ≤ B) → Flat L M f d → ∀ x,
        lm m (gau b) (fun g => f (x + g)) ≤ ∫ g, f (x + (g + m • act b (d x))) ∂(gau b) - m / 2 * ⟪d x, act b (d x)⟫ + K * δ ^ 4 := by
  set γ := stdGaussian (Ev r) with hγ
  have hcL : 0 ≤ Λ * L := mul_nonneg hΛ hL
  have i0 := std_poly (r := r) 4 (c := Λ * L) (s := Λ * L) hcL
  set J := ∫ ξ : Ev r, (‖ξ‖ + Λ * L) ^ 4 * Real.exp (Λ * L * (‖ξ‖ + Λ * L)) ∂γ with hJ
  have hJ0 : 0 ≤ J := integral_nonneg fun _ => by positivity
  refine ⟨Λ * (M ^ 2 * Real.exp (2 * Λ * B) * J), by positivity, fun m δ κ b f d hm hmΛ hδ hδ1 hκ hκb hκδ hf hfB h x => ?_⟩
  have hκm : Measurable (act κ) := (act κ).continuous.measurable
  have hg : gau b = γ.map (act κ) := root_std hκ hκb
  have hfb (z : Ev r) : Bdd fun g => f (z + g) := ⟨hf.comp (measurable_const_add z), B, fun _ => hfB _⟩
  rcases hm.eq_or_lt with rfl | hm0
  · simp only [lm, if_true, zero_smul, add_zero, zero_div, zero_mul, sub_zero]
    have : 0 ≤ Λ * (M ^ 2 * Real.exp (2 * Λ * B) * J) * δ ^ 4 := by positivity
    linarith
  set p := d x with hp
  set q := ⟪p, act b p⟫ with hq
  let z (ξ : Ev r) : Ev r := act κ ξ + m • act b p
  have hzm : Measurable z := hκm.add_const _
  let R (ξ : Ev r) : ℝ := f (x + z ξ) - f x - ⟪p, z ξ⟫
  have hRm : Measurable R := ((hf.comp (hzm.const_add x)).sub_const _).sub (by fun_prop)
  -- size of the displacement
  have hbp : ‖act b p‖ ≤ δ ^ 2 * L := by
    rw [← hκb, act_mul]
    have h1 := (act κ).le_opNorm (act κ p)
    have h2 := (act κ).le_opNorm p
    have h3 : ‖act κ‖ * ‖p‖ ≤ δ * L := mul_le_mul hκδ (h.small x) (norm_nonneg _) hδ
    calc _ ≤ ‖act κ‖ * ‖act κ p‖ := h1
      _ ≤ δ * (δ * L) := mul_le_mul hκδ (h2.trans h3) (norm_nonneg _) hδ
      _ = _ := by ring
  have hz (ξ : Ev r) : ‖z ξ‖ ≤ δ * (‖ξ‖ + Λ * L) := by
    have h1 : ‖act κ ξ‖ ≤ δ * ‖ξ‖ := ((act κ).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right hκδ (norm_nonneg _))
    have h2 : ‖m • act b p‖ ≤ Λ * (δ ^ 2 * L) := by
      rw [norm_smul, Real.norm_of_nonneg hm]; exact mul_le_mul hmΛ hbp (norm_nonneg _) hΛ
    have h3 : Λ * (δ ^ 2 * L) ≤ δ * (Λ * L) := by
      have : δ ^ 2 ≤ δ := by nlinarith
      have := mul_le_mul_of_nonneg_left this hcL
      linarith
    calc _ ≤ ‖act κ ξ‖ + ‖m • act b p‖ := norm_add_le _ _
      _ ≤ _ := by rw [mul_add]; linarith
  have ht0 (ξ : Ev r) : 0 ≤ ‖ξ‖ + Λ * L := by positivity
  have hR1 (ξ : Ev r) : |R ξ| ≤ M * (δ ^ 2 * (‖ξ‖ + Λ * L) ^ 2) := by
    refine (h.near x (z ξ)).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hz ξ) 2
  have hR2 (ξ : Ev r) : |R ξ| ≤ 2 * B + L * (‖ξ‖ + Λ * L) := by
    have h1 : |⟪p, z ξ⟫| ≤ L * (‖ξ‖ + Λ * L) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul (h.small x) ((hz ξ).trans (mul_le_of_le_one_left (ht0 ξ) hδ1)) (norm_nonneg _) hL)
    have h2 := (abs_sub (f (x + z ξ) - f x) ⟪p, z ξ⟫).trans (add_le_add ((abs_sub _ _).trans (add_le_add (hfB _) (hfB _))) h1)
    show |f (x + z ξ) - f x - ⟪p, z ξ⟫| ≤ _
    linarith
  -- the second order term
  have hS (ξ : Ev r) : (m * R ξ) ^ 2 * Real.exp |m * R ξ| ≤
      m * (Λ * (M ^ 2 * Real.exp (2 * Λ * B))) * δ ^ 4 * ((‖ξ‖ + Λ * L) ^ 4 * Real.exp (Λ * L * (‖ξ‖ + Λ * L))) := by
    have h1 : (R ξ) ^ 2 ≤ M ^ 2 * δ ^ 4 * (‖ξ‖ + Λ * L) ^ 4 := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (hR1 ξ) 2).trans (le_of_eq ?_); ring
    have h2 : |m * R ξ| ≤ 2 * Λ * B + Λ * L * (‖ξ‖ + Λ * L) := by
      rw [abs_mul, abs_of_pos hm0]
      refine (mul_le_mul hmΛ (hR2 ξ) (abs_nonneg _) hΛ).trans (le_of_eq ?_); ring
    have h3 : (m * R ξ) ^ 2 ≤ m * Λ * (M ^ 2 * δ ^ 4 * (‖ξ‖ + Λ * L) ^ 4) := by
      rw [mul_pow, sq m]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmΛ hm) h1 (sq_nonneg _) (by positivity)
    refine (mul_le_mul h3 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le (by positivity)).trans (le_of_eq ?_)
    rw [Real.exp_add]; ring
  have i1 : Integrable (fun ξ : Ev r => ‖ξ‖) γ := (IsGaussian.integrable_id (μ := γ)).norm
  have iR : Integrable R γ := by
    refine ((integrable_const (2 * B)).add ((i1.add (integrable_const (Λ * L))).const_mul L)).mono' hRm.aestronglyMeasurable
      (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_eq_abs]; exact hR2 ξ
  have hsq (ξ : Ev r) : 0 ≤ (m * R ξ) ^ 2 * Real.exp |m * R ξ| := by positivity
  have iT := i0.const_mul (m * (Λ * (M ^ 2 * Real.exp (2 * Λ * B))) * δ ^ 4)
  have iS : Integrable (fun ξ => (m * R ξ) ^ 2 * Real.exp |m * R ξ|) γ := by
    refine iT.mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (hsq ξ)]; exact hS ξ
  have iA : Integrable (fun ξ => 1 + m * R ξ) γ := (integrable_const _).add (iR.const_mul m)
  have iE : Integrable (fun ξ => Real.exp (m * R ξ)) γ := by
    refine (iA.add iS).mono' (by fun_prop) (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact exp_quad _
  -- change of measure
  set w := m • act κ p with hw
  have hκκ (v : Ev r) : act κ (act κ v) = act b v := by rw [← act_mul, hκb]
  have hwn : ‖w‖ ^ 2 = m ^ 2 * q := by
    rw [hw, norm_smul, mul_pow, Real.norm_of_nonneg hm, ← real_inner_self_eq_norm_sq, act_symm hκ, hκκ]
  have hκw : act κ w = m • act b p := by rw [hw, map_smul, hκκ]
  have hξw (ξ : Ev r) : ⟪ξ, w⟫ = m * ⟪p, act κ ξ⟫ := by rw [hw, inner_smul_right, ← act_symm hκ, real_inner_comm]
  have hpz (ξ : Ev r) : ⟪p, z ξ⟫ = ⟪p, act κ ξ⟫ + m * q := by
    show ⟪p, act κ ξ + m • act b p⟫ = _
    rw [inner_add_right, inner_smul_right]
  have hφ : Measurable fun ξ : Ev r => Real.exp (m * f (x + act κ ξ)) * Real.exp (-(⟪ξ, w⟫ - ‖w‖ ^ 2 / 2)) := by
    have h1 : Measurable fun ξ : Ev r => f (x + act κ ξ) := hf.comp (hκm.const_add x)
    fun_prop
  have h1 := std_shift hφ w
  have h2 (ξ : Ev r) : Real.exp (⟪ξ, w⟫ - ‖w‖ ^ 2 / 2) * (Real.exp (m * f (x + act κ ξ)) * Real.exp (-(⟪ξ, w⟫ - ‖w‖ ^ 2 / 2))) =
      Real.exp (m * f (x + act κ ξ)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h3 (ξ : Ev r) : Real.exp (m * f (x + act κ (ξ + w))) * Real.exp (-(⟪ξ + w, w⟫ - ‖w‖ ^ 2 / 2)) =
      Real.exp (m * (f x + m / 2 * q)) * Real.exp (m * R ξ) := by
    have e1 : x + act κ (ξ + w) = x + z ξ := by rw [map_add, hκw]
    have e2 : f (x + z ξ) = f x + ⟪p, act κ ξ⟫ + m * q + R ξ := by
      show _ = f x + ⟪p, act κ ξ⟫ + m * q + (f (x + z ξ) - f x - ⟪p, z ξ⟫)
      rw [hpz]; ring
    rw [e1, e2, inner_add_left, real_inner_self_eq_norm_sq, hξw, hwn, ← Real.exp_add, ← Real.exp_add]
    congr 1; ring
  simp_rw [h2, h3] at h1
  rw [integral_const_mul] at h1
  have e1 : ∫ g, Real.exp (m * f (x + g)) ∂(gau b) = ∫ ξ, Real.exp (m * f (x + act κ ξ)) ∂γ := by
    rw [hg]
    exact integral_map (f := fun g => Real.exp (m * f (x + g))) hκm.aemeasurable ((hfb x).exp m).1.aestronglyMeasurable
  have hEp : 0 < ∫ ξ, Real.exp (m * R ξ) ∂γ := integral_exp_pos iE
  have e2 : lm m (gau b) (fun g => f (x + g)) = f x + m / 2 * q + m⁻¹ * Real.log (∫ ξ, Real.exp (m * R ξ) ∂γ) := by
    rw [lm, if_neg hm0.ne', e1, ← h1, Real.log_mul (Real.exp_pos _).ne' hEp.ne', Real.log_exp]
    field_simp
  have e3 : ∫ ξ, R ξ ∂γ = ∫ g, f (x + (g + m • act b p)) ∂(gau b) - f x - m * q := by
    have a1 : ∫ g, f (x + (g + m • act b p)) ∂(gau b) = ∫ ξ, f (x + z ξ) ∂γ := by
      rw [hg]
      exact integral_map (f := fun g => f (x + (g + m • act b p))) hκm.aemeasurable (hf.comp (by fun_prop)).aestronglyMeasurable
    have a2 : Integrable (fun ξ => f (x + z ξ)) γ :=
      Integrable.of_bound (hf.comp (hzm.const_add x)).aestronglyMeasurable B (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hfB _)
    have a3 : Integrable (fun ξ : Ev r => ⟪p, act κ ξ⟫) γ := by
      simp_rw [← act_symm hκ]
      exact (IsGaussian.integrable_id (μ := γ)).const_inner _
    have a4 : ∫ ξ : Ev r, ⟪p, act κ ξ⟫ ∂γ = 0 := by
      simp_rw [← act_symm hκ]
      have := integral_inner (𝕜 := ℝ) (IsGaussian.integrable_id (μ := γ)) (act κ p)
      simp only [id_eq] at this
      rw [this, show ∫ x : Ev r, x ∂γ = 0 from integral_id_stdGaussian, inner_zero_right]
    have a5 (ξ : Ev r) : R ξ = f (x + z ξ) - f x - (⟪p, act κ ξ⟫ + m * q) := by
      show f (x + z ξ) - f x - ⟪p, z ξ⟫ = _
      rw [hpz]
    have a6 : Integrable (fun ξ => f (x + z ξ) - f x) γ := a2.sub (integrable_const _)
    have a7 : Integrable (fun ξ : Ev r => ⟪p, act κ ξ⟫ + m * q) γ := a3.add (integrable_const _)
    simp_rw [a5]
    rw [integral_sub a6 a7, integral_sub a2 (integrable_const _), integral_add a3 (integrable_const _), a4, a1]
    simp
  have e4 : Real.log (∫ ξ, Real.exp (m * R ξ) ∂γ) ≤ m * ∫ ξ, R ξ ∂γ + m * (Λ * (M ^ 2 * Real.exp (2 * Λ * B))) * δ ^ 4 * J := by
    have a1 : ∫ ξ, Real.exp (m * R ξ) ∂γ ≤ ∫ ξ, ((1 + m * R ξ) + m * (Λ * (M ^ 2 * Real.exp (2 * Λ * B))) * δ ^ 4 *
        ((‖ξ‖ + Λ * L) ^ 4 * Real.exp (Λ * L * (‖ξ‖ + Λ * L)))) ∂γ :=
      integral_mono iE (iA.add iT) fun ξ => (exp_quad _).trans (add_le_add le_rfl (hS ξ))
    rw [integral_add iA iT, integral_add (integrable_const _) (iR.const_mul m), integral_const_mul, integral_const_mul] at a1
    have a2 := Real.log_le_sub_one_of_pos hEp
    simp only [integral_const, probReal_univ, one_smul] at a1
    linarith
  have e5 := mul_le_mul_of_nonneg_left e4 (inv_nonneg.mpr hm)
  have e6 : m⁻¹ * (m * ∫ ξ, R ξ ∂γ + m * (Λ * (M ^ 2 * Real.exp (2 * Λ * B))) * δ ^ 4 * J) =
      ∫ ξ, R ξ ∂γ + Λ * (M ^ 2 * Real.exp (2 * Λ * B) * J) * δ ^ 4 := by field_simp
  rw [e6, e3] at e5
  rw [e2]
  linarith
end Projection.Law
#print axioms Projection.Law.short_step
#print axioms Projection.Law.Flat.step
#print axioms Projection.Law.soft_flat
#print axioms Projection.Law.soft_close
