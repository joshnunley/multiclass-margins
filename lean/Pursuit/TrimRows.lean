import Pursuit.GaussConc
import Pursuit.Retain
import Mathlib.MeasureTheory.Constructions.Pi
/-! Independent Gaussian rows: energy of a projection, joint law as a single
Gaussian vector, and the refitting argument on a fixed set of kept rows. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {E F Θ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- The law of `n` independent standard Gaussian rows. -/
abbrev rows (ι : Type*) [Fintype ι] (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure (ι → E) :=
  Measure.pi fun _ => stdGaussian E

theorem rows_law (ι : Type*) [Fintype ι] :
    (rows ι E).map (toLp 2) = stdGaussian (PiLp 2 fun _ : ι => E) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_pi, charFun_stdGaussian]
  simp_rw [charFun_stdGaussian, ← Complex.exp_sum]
  congr 1
  have h := congrArg (fun a : ℝ => (a : ℂ)) (PiLp.norm_sq_eq_of_L2 (fun _ : ι => E) t)
  push_cast at h
  rw [h, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  simp [neg_div]

theorem dual_energy (L : StrongDual ℝ E) : ∫ x, L x ^ 2 ∂(stdGaussian E) = ‖L‖ ^ 2 := by
  rw [← variance_dual_stdGaussian, variance_of_integral_eq_zero L.continuous.aemeasurable
    (integral_strongDual_stdGaussian L)]

theorem dual_sq_integrable (L : StrongDual ℝ E) : Integrable (fun x => L x ^ 2) (stdGaussian E) :=
  ((IsGaussian.memLp_two_id (μ := stdGaussian E)).continuousLinearMap_comp L).integrable_sq

/-- A contraction to `F` has mean square at most the dimension of `F`. -/
theorem energy_le {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) :
    ∫⁻ x, ‖A x‖ₑ ^ 2 ∂(stdGaussian E) ≤ Module.finrank ℝ F := by
  let b := stdOrthonormalBasis ℝ F
  let L (j) : StrongDual ℝ E := (innerSL ℝ (b j)).comp A
  have hL (j) : ‖L j‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm, b.orthonormal.1 j, one_mul]
    exact hA
  have e (x : E) : ‖A x‖ₑ ^ 2 = ENNReal.ofReal (∑ j, L j x ^ 2) := by
    have : ∑ j, L j x ^ 2 = ‖A x‖ ^ 2 := by
      rw [← b.sum_sq_inner_right (A x)]
      rfl
    rw [this, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun j _ => dual_sq_integrable (L j))
    (Eventually.of_forall fun x => Finset.sum_nonneg fun j _ => sq_nonneg _),
    integral_finsetSum _ fun j _ => dual_sq_integrable (L j)]
  simp_rw [dual_energy]
  calc ENNReal.ofReal (∑ j, ‖L j‖ ^ 2) ≤ ENNReal.ofReal (∑ _j : Fin (Module.finrank ℝ F), 1) :=
        ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun j _ => pow_le_one₀ (norm_nonneg _) (hL j))
    _ = _ := by simp

theorem rows_energy_le {ι : Type*} [Fintype ι] {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) :
    ∫⁻ X, ∑ i, ‖A (X i)‖ₑ ^ 2 ∂(rows ι E) ≤ Fintype.card ι * Module.finrank ℝ F := by
  have hm : Measurable (fun x : E => ‖A x‖ₑ ^ 2) := (A.continuous.measurable.enorm).pow_const 2
  have hi (i : ι) : Measurable (fun X : ι → E => ‖A (X i)‖ₑ ^ 2) := hm.comp (measurable_pi_apply i)
  rw [lintegral_finsetSum _ fun i _ => hi i]
  have (i : ι) : ∫⁻ X, ‖A (X i)‖ₑ ^ 2 ∂(rows ι E) = ∫⁻ x, ‖A x‖ₑ ^ 2 ∂(stdGaussian E) :=
    (measurePreserving_eval (fun _ : ι => stdGaussian E) i).lintegral_comp hm
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_right (energy_le hA) _

/-- Joint sample of a mark and a fitted score. -/
def fitted {ι : Type*} (θ : ι → Θ) (A : E →L[ℝ] F) (X : ι → E) (i : ι) : WithLp 2 (Θ × F) :=
  toLp 2 (θ i, A (X i))

theorem fitted_edist {ι : Type*} (θ : ι → Θ) (A B : E →L[ℝ] F) (X Y : ι → E) (i : ι) :
    edist (fitted θ A X i) (fitted θ B Y i) = edist (A (X i)) (B (Y i)) := by
  rw [edist_dist, edist_dist, fitted, fitted, WithLp.prod_dist_eq_of_L2]
  simp

theorem fitted_energy {ι : Type*} (θ : ι → Θ) (A : E →L[ℝ] F) (X : ι → E) (i : ι) :
    edist (fitted θ A X i) 0 ^ 2 = ‖θ i‖ₑ ^ 2 + ‖A (X i)‖ₑ ^ 2 := by
  rw [edist_zero_right, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    fitted, WithLp.prod_norm_sq_eq_of_L2]
  rfl

end Projection.Law
#print axioms Projection.Law.rows_law
#print axioms Projection.Law.rows_energy_le
#print axioms Projection.Law.fitted_edist
#print axioms Projection.Law.fitted_energy
