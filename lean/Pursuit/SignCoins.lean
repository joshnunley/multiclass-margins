import Pursuit.SignScore
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
/-! Independent node signs, before and after the one-level bias. -/
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace Projection.Clock.Sign
abbrev Coins := ℕ → Bool
def spin (x : Bool) : ℝ := if x then 1 else -1
def chance (r : ℝ) := exp r / (exp r + exp (-r))
def coin (r : ℝ) : Measure Bool :=
  ENNReal.ofReal (chance r) • Measure.dirac true +
  ENNReal.ofReal (chance (-r)) • Measure.dirac false

theorem chance_pos (r : ℝ) : 0 < chance r := by unfold chance; positivity

instance prob (r : ℝ) : IsProbabilityMeasure (coin r) := by
  have e : chance r + chance (-r) = 1 := by
    unfold chance
    rw [neg_neg,add_comm (exp (-r)),← add_div,div_self (by positivity)]
  constructor
  simp only [coin,Measure.add_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add (chance_pos _).le (chance_pos _).le,e,ENNReal.ofReal_one]

abbrev signs (r : ℝ) := Measure.infinitePi (fun _ : ℕ => coin r)

@[simp] theorem spin_abs (x : Bool) : |spin x| = 1 := by cases x <;> simp [spin]
@[simp] theorem spin_sq (x : Bool) : spin x * spin x = 1 := by cases x <;> simp [spin]

theorem spin_mean (r : ℝ) : (∫ x, spin x ∂coin r) = tanh r := by
  have e (x : Bool) (a : ℝ) :
      Integrable spin (ENNReal.ofReal a • Measure.dirac x) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [coin,integral_add_measure (e _ _) (e _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal (chance_pos _).le,
    ENNReal.toReal_ofReal (chance_pos _).le]
  simp only [smul_eq_mul,spin,ite_true,Bool.false_eq_true,ite_false,mul_one,mul_neg,← sub_eq_add_neg]
  rw [tanh_eq,chance,chance,neg_neg,add_comm (exp (-r)),← sub_div]

theorem mean (r : ℝ) (i : ℕ) : (∫ z, spin (z i) ∂signs r) = tanh r := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable (measurable_of_countable spin).aestronglyMeasurable,
    Measure.infinitePi_map_eval,spin_mean]

theorem orthogonal {i j : ℕ} (h : i ≠ j) :
    (∫ z, spin (z i) * spin (z j) ∂signs 0) = 0 := by
  have p := (iIndepFun_infinitePi (P:=fun _ : ℕ => coin 0)
    (X:=fun _ => spin) (fun _ => measurable_of_countable _)).indepFun h
  have k (n : ℕ) : Measurable (fun z : Coins => spin (z n)) :=
    (measurable_of_countable spin).comp (measurable_pi_apply n)
  exact (p.integral_mul_eq_mul_integral (k _).aestronglyMeasurable (k _).aestronglyMeasurable).trans
    (by rw [mean,mean]; simp [tanh_eq])

theorem lookup {Ω : Type} [MeasurableSpace Ω] {i : Ω → ℕ} (hi : Measurable i) :
    Measurable (fun z : Ω × Coins => spin (z.2 (i z.1))) := by
  have m : Measurable (fun z : ℕ × Coins => spin (z.2 z.1)) := measurable_from_prod_countable_right
    (fun k => (measurable_of_countable spin).comp (measurable_pi_apply k))
  exact m.comp ((hi.comp measurable_fst).prodMk measurable_snd)

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.mean
#print axioms Projection.Clock.Sign.orthogonal
#print axioms Projection.Clock.Sign.lookup
