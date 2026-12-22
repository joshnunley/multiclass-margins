import Pursuit.TrimFrames
import Pursuit.OpBound
import Pursuit.FrameBall
import Pursuit.Cones
import Pursuit.LogMean
import Mathlib.Algebra.Order.Chebyshev
/-! Averages of a bounded Lipschitz function over the sample seen through a
frame. They are Lipschitz in the frame, and their log integral over frames is
close to the largest average. -/
open MeasureTheory ProbabilityTheory Set WithLp Matrix
open scoped ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r n d : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Marks paired with `r` fitted scores. -/
abbrev Joint (Θ : Type*) (r : ℕ) := WithLp 2 (Θ × EuclideanSpace ℝ (Fin r))

/-- Average of `H` over the observations. -/
def avg (H : Joint Θ r → ℝ) (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ i, H (sample θ U X i)

theorem avg_emp {L B : ℝ} {H : Joint Θ r → ℝ} (h : BL L B H) (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ)
    (U : Matrix (Fin d) (Fin r) ℝ) : ∫ x, H x ∂(emp (sample θ U X)) = avg H θ X U := by
  rw [emp, integral_smul_measure, integral_finsetSum_measure]
  · simp [avg, integral_dirac]
  · exact fun i _ => h.integrable _

/-- Every direction has norm at most `M √n` in the score matrix. -/
def Op (M : ℝ) (X : Fin n → Fin d → ℝ) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin d), ‖scores (fun i => (toLp 2 (X i) : EuclideanSpace ℝ (Fin d))) v‖ ≤
    M * Real.sqrt n * ‖v‖

theorem score_energy {M : ℝ} {X : Fin n → Fin d → ℝ} (hX : Op M X) (W : Matrix (Fin d) (Fin r) ℝ) :
    ∑ i, ‖(toLp 2 (Wᵀ *ᵥ X i) : EuclideanSpace ℝ (Fin r))‖ ^ 2 ≤ M ^ 2 * n * ‖vec W‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [Finset.sum_comm, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (hX (toLp 2 fun j => W j c)) 2
  rw [scores_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.real_norm_sq_eq] at h
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mulVec, dotProduct, PiLp.inner_apply]

theorem sample_dist (θ : Fin n → Θ) (U V : Matrix (Fin d) (Fin r) ℝ) (X : Fin n → Fin d → ℝ) (i : Fin n) :
    dist (sample θ U X i) (sample θ V X i) = ‖(toLp 2 ((U - V)ᵀ *ᵥ X i) : EuclideanSpace ℝ (Fin r))‖ := by
  rw [sample, sample, WithLp.prod_dist_eq_of_L2]
  change √(dist (θ i) (θ i) ^ 2 + dist (toLp 2 (Uᵀ *ᵥ X i) : EuclideanSpace ℝ (Fin r)) (toLp 2 (Vᵀ *ᵥ X i)) ^ 2) = _
  rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg, dist_eq_norm]
  congr 1
  change toLp 2 (Uᵀ *ᵥ X i) - toLp 2 (Vᵀ *ᵥ X i) = _
  rw [← WithLp.toLp_sub, ← sub_mulVec, transpose_sub]

theorem avg_lip {L B M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {H : Joint Θ r → ℝ} (h : BL L B H) (θ : Fin n → Θ)
    {X : Fin n → Fin d → ℝ} (hX : Op M X) (U V : Matrix (Fin d) (Fin r) ℝ) :
    avg H θ X U ≤ avg H θ X V + L * M * dist (vec U) (vec V) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : 0 ≤ L * M * dist (vec U) (vec V) := by positivity
    have (W : Matrix (Fin d) (Fin r) ℝ) : avg H θ X W = 0 := by simp [avg]
    rw [this, this]; linarith
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  let a (i : Fin n) : ℝ := dist (sample θ U X i) (sample θ V X i)
  have h1 : ∑ i, a i ^ 2 ≤ M ^ 2 * n * dist (vec U) (vec V) ^ 2 := by
    rw [dist_eq_norm, vec_sub]
    simp only [a, sample_dist]
    exact score_energy hX (U - V)
  have h2 : (∑ i, a i) ^ 2 ≤ n * ∑ i, a i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := a)
    simpa using this
  have h3 : ∑ i, a i ≤ n * (M * dist (vec U) (vec V)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ n * (M ^ 2 * n * dist (vec U) (vec V) ^ 2) := h2.trans (mul_le_mul_of_nonneg_left h1 hn0.le)
      _ = _ := by ring
  have h4 : ∑ i, H (sample θ U X i) ≤ ∑ i, H (sample θ V X i) + L * ∑ i, a i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => h.lip _ _
  calc avg H θ X U ≤ (n:ℝ)⁻¹ * (∑ i, H (sample θ V X i) + L * (n * (M * dist (vec U) (vec V)))) :=
        mul_le_mul_of_nonneg_left (h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h3 hL)))
          (inv_nonneg.mpr hn0.le)
    _ = _ := by rw [avg]; field_simp

theorem sample_continuous (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) (i : Fin n) :
    Continuous (fun U : Matrix (Fin d) (Fin r) ℝ => sample θ U X i) := by
  refine (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk ?_)
  exact (PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_transpose.matrix_mulVec continuous_const)

variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

theorem avg_bdd {L B : ℝ} {H : Joint Θ r → ℝ} (h : BL L B H) (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) :
    Bdd (avg H θ X : Matrix (Fin d) (Fin r) ℝ → ℝ) := by
  refine ⟨(continuous_const.mul (continuous_finsetSum _ fun i _ =>
    h.lipschitz.continuous.comp (sample_continuous θ X i))).measurable, |(n:ℝ)⁻¹| * (n * B), fun U => ?_⟩
  rw [avg, abs_mul]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (abs_nonneg _)
  refine (Finset.sum_le_sum fun i _ => h.bdd (sample θ U X i)).trans ?_
  simp

/-- The largest average is bounded by the log integral over frames. -/
theorem avg_le_lm {L B M K : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {H : Joint Θ r → ℝ} (h : BL L B H)
    (θ : Fin n → Θ) {X : Fin n → Fin d → ℝ} (hX : Op M X) (hn : n ≠ 0) (hd : (d:ℝ) ≤ K * n)
    {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (hσ : Rotation.Invariant σ)
    {U₀ : Matrix (Fin d) (Fin r) ℝ} (h₀ : U₀ᵀ * U₀ = 1) {η : ℝ} (hη : 0 < η) :
    avg H θ X U₀ ≤ lm n σ (avg H θ X) + L * M * η + K * r * Real.log (1 + 2 * Real.sqrt r / η) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set A : Set (Matrix (Fin d) (Fin r) ℝ) := {U | dist (vec U) (vec U₀) ≤ η} with hA
  set a := avg H θ X U₀ - L * M * η with ha
  set c : ℝ := 1 + 2 * Real.sqrt r / η with hc
  have hc1 : 1 ≤ c := by
    have : 0 ≤ 2 * Real.sqrt r / η := by positivity
    linarith
  have hmA : MeasurableSet A :=
    (isClosed_le (vec_continuous.dist continuous_const) continuous_const).measurableSet
  have hb := avg_bdd (d := d) h θ X
  have h1 : σ.real A * Real.exp (n * a) ≤ ∫ U, Real.exp (n * avg H θ X U) ∂σ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) (hb.exp n).int.integrableOn
      hmA fun U hU => ?_).trans (setIntegral_le_integral (hb.exp n).int
        (Filter.Eventually.of_forall fun U => (Real.exp_pos _).le))
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ hn0.le
    have h2 := avg_lip hL hM h θ hX U₀ U
    rw [dist_comm] at h2
    have h3 := mul_le_mul_of_nonneg_left (show dist (vec U) (vec U₀) ≤ η from hU) (mul_nonneg hL hM)
    linarith
  have h4 : 1 ≤ c ^ (d * r) * σ.real A := by
    have h := ball_mass hσ h₀ hη
    rw [← hc, ← hA, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul (by positivity),
      ENNReal.one_le_ofReal] at h
    exact h
  have hσA : 0 < σ.real A := by
    by_contra hh
    have : σ.real A = 0 := le_antisymm (not_lt.mp hh) measureReal_nonneg
    rw [this, mul_zero] at h4; linarith
  have h5 : Real.log (σ.real A) + n * a ≤ n * lm n σ (avg H θ X) := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul hσA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    rw [lm, if_neg hn0.ne', ← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]
    exact this
  have h6 : 0 ≤ (d * r : ℕ) * Real.log c + Real.log (σ.real A) := by
    have := Real.log_nonneg h4
    rwa [Real.log_mul (by positivity) hσA.ne', Real.log_pow] at this
  have h7 : ((d * r : ℕ) : ℝ) * Real.log c ≤ n * (K * r * Real.log c) := by
    push_cast
    have : (d:ℝ) * (r * Real.log c) ≤ K * n * (r * Real.log c) :=
      mul_le_mul_of_nonneg_right hd (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hc1))
    linarith
  have h8 : n * a ≤ n * (lm n σ (avg H θ X) + K * r * Real.log c) := by rw [mul_add]; linarith
  have := le_of_mul_le_mul_left h8 hn0
  linarith

end Projection.Law
#print axioms Projection.Law.avg_lip
#print axioms Projection.Law.avg_le_lm
