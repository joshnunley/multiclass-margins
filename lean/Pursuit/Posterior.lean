import Pursuit.Insertion
/-! The annealed measure after restoration, retaining all m tilted copies.
This gives law-level hypotheses for transporting arbitrary readouts. -/
open MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
namespace Projection.Replica.System
variable {l u B : ℝ} {m : ℕ}
variable (s : System l u)

abbrev Sample (m : ℕ) := s.Worlds × (Fin m → s.Seed)
abbrev prior (m : ℕ) := s.noise.prod (copies s.base (Fin m))
def density (m : ℕ) (z : s.Sample m) := s.weights z.1 z.2 * (s.Z z.1 ^ m)⁻¹
def posterior (m : ℕ) := (s.prior m).withDensity (fun z => ENNReal.ofReal (s.density m z))

theorem density_meas (m : ℕ) : Measurable (s.density m) :=
  s.weights_meas.mul ((s.measZ.comp measurable_fst).pow_const m).inv

theorem density_pos (z : s.Sample m) : 0 ≤ s.density m z :=
  mul_nonneg (Finset.prod_nonneg fun i _ => s.pos.le.trans (s.bd z.1 (z.2 i)).1)
    (inv_nonneg.mpr (pow_nonneg (s.pos.le.trans (s.rangeZ _).1) _))

theorem inverse_bd (w : s.Worlds) (m : ℕ) : ‖(s.Z w ^ m)⁻¹‖ ≤ (l ^ m)⁻¹ := by
  have h := pow_le_pow_left₀ s.pos.le (s.rangeZ w).1 m
  rw [Real.norm_of_nonneg (inv_nonneg.mpr ((pow_pos s.pos m).le.trans h))]
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos s.pos m) h

variable {s} {F : s.Test m}

theorem posterior_integral (h : s.Control F B) :
    (∫ z, Function.uncurry F z ∂s.posterior m) = Gibbs s F := by
  have hi : Integrable (fun z : s.Sample m =>
      s.Numer F z.1 z.2 * (s.Z z.1 ^ m)⁻¹) (s.prior m) :=
    h.numer.mul_bdd (((s.measZ.comp measurable_fst).pow_const m).inv.aestronglyMeasurable)
      (Eventually.of_forall fun z => s.inverse_bd _ _)
  rw [posterior,integral_withDensity_eq_integral_toReal_smul
    (s.density_meas m).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (integral_congr_ae ?_) ((integral_prod _ hi).trans ?_)
  · filter_upwards with z
    rw [ENNReal.toReal_ofReal (s.density_pos z),smul_eq_mul,mul_comm,density,←mul_assoc]
    rfl
  · apply integral_congr_ae
    filter_upwards with w
    rw [integral_mul_const,s.restored]
    rfl

instance posterior_prob (s : System l u) (m : ℕ) : IsProbabilityMeasure (s.posterior m) := by
  have h : s.Control (m:=m) (fun _ _ => 1) 1 :=
    ⟨integrable_const _,by simp [Function.uncurry]⟩
  have hi : Integrable (s.density m) (s.prior m) := by
    have e := h.numer.mul_bdd (((s.measZ.comp measurable_fst).pow_const m).inv.aestronglyMeasurable)
      (Eventually.of_forall fun z => s.inverse_bd _ _)
    simp only [Function.uncurry,Numer,one_mul,Pi.inv_apply,Function.comp_apply] at e
    exact e
  rw [isProbabilityMeasure_iff,posterior,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (s.density_pos (m:=m)))]
  have e (w : s.Worlds) : (∫ z, s.density m (w,z) ∂copies s.base (Fin m)) = 1 := by
    simp only [density,integral_mul_const,s.Zpow]
    exact mul_inv_cancel₀ (pow_ne_zero _ (s.pos.trans_le (s.rangeZ w).1).ne')
  rw [integral_prod _ hi]
  simp only [e,integral_const,probReal_univ,one_smul,ENNReal.ofReal_one]

end Projection.Replica.System
#print axioms Projection.Replica.System.posterior_integral
#print axioms Projection.Replica.System.posterior_prob
