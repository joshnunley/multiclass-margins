import Pursuit.SignCoins
import Pursuit.SignEdges
/-! Color a countable partition. The node identity is read off from the
old samples. The extra randomness lives on a separate product space. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Clock.Sign
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {R : Ω → Table} {x : ℝ}

structure Nodes (μ : Measure Ω) (R : Ω → Table) (x : ℝ) where
  node : ℕ → Ω → ℕ
  meas : ∀ i, Measurable (node i)
  link : ∀ i j, i ≠ j → ∀ᵐ w ∂μ, node i w = node j w ↔ x ≤ R w i j

variable (d : Nodes μ R x) (i j : ℕ) {B : Set Ω}

def Nodes.val (z : Ω × Coins) := spin (z.2 (d.node i z.1))
def Nodes.test (B : Set Ω) (z : Ω × Coins) := B.indicator 1 z.1 * d.val i z

@[fun_prop] theorem Nodes.val_meas : Measurable (d.val i) := lookup (d.meas i)
@[simp] theorem Nodes.val_abs (z : Ω × Coins) : |d.val i z| = 1 := spin_abs _
theorem Nodes.test_meas (b : MeasurableSet B) : Measurable (d.test i B) :=
  ((measurable_one.indicator b).comp measurable_fst).mul (d.val_meas i)
theorem Nodes.test_bd (B : Set Ω) (z : Ω × Coins) : |d.test i B z| ≤ 1 := by
  by_cases h : z.1 ∈ B <;> simp [test,h]

variable [IsProbabilityMeasure μ]

theorem Nodes.post (b : MeasurableSet B) (r : ℝ) :
    (∫ z, d.test i B z ∂μ.prod (signs r)) = μ.real B * Real.tanh r := by
  have k : Integrable (d.test i B) (μ.prod (signs r)) :=
    Integrable.of_bound (d.test_meas i b).aestronglyMeasurable 1 (Eventually.of_forall
      (fun z => by simpa [Real.norm_eq_abs] using d.test_bd i B z))
  rw [integral_prod _ k]
  simp only [test,val,integral_const_mul,mean,integral_mul_const,integral_indicator_one b]

theorem Nodes.diag (b : MeasurableSet B) :
    (∫ z, d.test i B z * d.val i z ∂μ.prod (signs 0)) = μ.real B := by
  simp only [test,val,mul_assoc,spin_sq,mul_one]
  rw [integral_prod _ _]
  · simp [integral_indicator_one b]
  exact ((integrable_const _).indicator b).comp_fst _

theorem Nodes.pair (b : MeasurableSet B) (ij : i ≠ j) :
    (∫ z, d.test i B z * d.val j z ∂μ.prod (signs 0)) =
      μ.real {w | w ∈ B ∧ x ≤ R w i j} := by
  have k : Integrable (fun z => d.test i B z * d.val j z) (μ.prod (signs 0)) := by
    refine Integrable.of_bound ((d.test_meas i b).mul (d.val_meas j)).aestronglyMeasurable 1
      (Eventually.of_forall fun z => ?_)
    simpa [Real.norm_eq_abs,abs_mul] using d.test_bd i B z
  have a : MeasurableSet {w | w ∈ B ∧ d.node i w = d.node j w} :=
    b.inter (measurableSet_eq_fun (d.meas i) (d.meas j))
  have e : μ {w | w ∈ B ∧ x ≤ R w i j} = μ {w | w ∈ B ∧ d.node i w = d.node j w} := by
    apply measure_congr
    filter_upwards [d.link i j ij] with w hw
    exact propext (and_congr_right fun _ => hw.symm)
  rw [integral_prod _ k,measureReal_def,e,← measureReal_def,← integral_indicator_one a]
  apply integral_congr_ae
  refine Eventually.of_forall fun w => ?_
  by_cases h : d.node i w = d.node j w
  · by_cases t : w ∈ B <;> simp [test,val,h,t]
  simp [test,val,mul_assoc,integral_const_mul,orthogonal h,h]

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Nodes.post
#print axioms Projection.Clock.Sign.Nodes.diag
#print axioms Projection.Clock.Sign.Nodes.pair
