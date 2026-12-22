import Pursuit.ColorShape
/-! The sole nonconstant mark transition has the exact tilted Bernoulli
law. All descendant steps with a fixed sign return the same energy. -/
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Color
open Projection.Clock.Sign
variable {s : ℝ}

theorem constant {A : Type} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (hs : 0 < s) (r : ℝ) : up s μ (fun _ => r) = r := by
  rw [up,Z,integral_const,probReal_univ,one_smul,log_exp,mul_div_cancel_left₀ _ hs.ne']

def score (t : ℝ) (x : Bool) := t * spin x

theorem step (hs : 0 < s) (t : ℝ) : FiniteStep s (coin 0) (score t) :=
  (bounded_step (coin 0) hs (measurable_of_countable _) (c:=|t|) (f:=score t)
    (fun x => by simp [score,abs_mul])).1

theorem normal (t : ℝ) : Z s (coin 0) (score t) = (exp (t*s) + exp (-(t*s))) / 2 := by
  let F := fun x => exp (s * score t x)
  have k (x : Bool) (a : ℝ) :
      Integrable F (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [Z,coin,integral_add_measure (k _ _) (k _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (chance_pos _).le,
    ENNReal.toReal_ofReal (chance_pos _).le]
  simp [F,chance,spin,score,mul_comm t s]
  ring

theorem atom (r : ℝ) (x : Bool) :
    (coin r).real {x} = exp (r * spin x) / (exp r + exp (-r)) := by
  cases x <;> simp [measureReal_def,coin,spin,ENNReal.toReal_ofReal (chance_pos _).le,
    smul_eq_mul] <;> simp [chance,add_comm]

theorem tilted (hs : 0 < s) (t : ℝ) :
    law s (coin 0) (score t) = coin (t*s) := by
  have := (step hs t).probability
  apply Measure.ext_of_singleton
  intro x
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [law,withDensity_apply _ (measurableSet_singleton _),lintegral_singleton,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,← measureReal_def,
    ← measureReal_def,atom,atom,(step hs t).weight,normal,score,mul_left_comm s t,← mul_assoc]
  rw [div_div_eq_mul_div]
  simp
  ring

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.constant
#print axioms Projection.Cascade.Color.normal
#print axioms Projection.Cascade.Color.tilted
