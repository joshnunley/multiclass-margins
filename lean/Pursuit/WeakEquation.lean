import Pursuit.SignClock
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
/-! Write the insertion rule as equality of two finite measures.
This form is stable under weak convergence even at ties. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Clock.Weak
variable {n : ℕ} (μ : ProbabilityMeasure Table) (ν : ProbabilityMeasure ℝ) (i : Fin n)

def pair (j : ℕ) (w : Table) := (cut n w,w i j)
theorem cut_cont (n : ℕ) : Continuous (cut n) := by unfold cut; fun_prop
theorem pair_cont (j : ℕ) : Continuous (pair i j) :=
  (cut_cont n).prodMk ((continuous_apply j).comp (continuous_apply i.val))

def linked (j : ℕ) : FiniteMeasure (Square n × ℝ) :=
  (μ.map (pair_cont i j).measurable.aemeasurable).toFiniteMeasure

def fresh (n : ℕ) : FiniteMeasure (Square n × ℝ) :=
  ((μ.map (cut_cont n).measurable.aemeasurable).prod ν).toFiniteMeasure

def left := n • linked μ i n
def right := fresh μ ν n + ∑ j : Fin n, if i = j then 0 else linked μ i j

variable {A : Set (Square n)} {E : Set ℝ}
theorem linked_eval (j : ℕ) (a : MeasurableSet A) (e : MeasurableSet E) :
    (linked μ i j : Measure _) (A ×ˢ E) = (μ : Measure Table) {w | cut n w ∈ A ∧ w i j ∈ E} :=
  Measure.map_apply (pair_cont i j).measurable (a.prod e)

theorem left_eval (a : MeasurableSet A) (e : MeasurableSet E) :
    (left μ i : Measure _) (A ×ˢ E) = (n:ℝ≥0∞) * (μ : Measure Table)
      {w | panels id n w ∈ A ∧ w i n ∈ E} := by
  rw [left,FiniteMeasure.toMeasure_smul,Measure.smul_apply,nsmul_eq_mul,linked_eval μ i n a e]
  rfl

theorem right_eval (a : MeasurableSet A) (e : MeasurableSet E) :
    (right μ ν i : Measure _) (A ×ˢ E) =
      sectionMass ((μ : Measure Table).map (panels id n)) A i E ν := by
  have k : (fresh μ ν n : Measure _) (A ×ˢ E) =
      ((μ : Measure Table).map (panels id n)) A * (ν : Measure ℝ) E :=
    Measure.prod_prod _ _
  rw [right,FiniteMeasure.toMeasure_add,Measure.add_apply,k,sectionMass,FiniteMeasure.toMeasure_sum,
    Measure.finsetSum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split
  · rfl
  have m : MeasurableSet {z : Square n | z (i,j) ∈ E} := measurable_pi_apply _ e
  rw [linked_eval μ i _ a e,Measure.map_apply (show Measurable (panels id n) from
    (cut_cont n).measurable) (a.inter m)]
  rfl

theorem equation {c : ℝ} (h : GG (μ : Measure Table) id ν c) :
    left μ i = right μ ν i := by
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_prod
  intro A E a e
  rw [left_eval μ i a e,right_eval μ ν i a e]
  exact h.insert n A a i E e

end Projection.Clock.Weak
#print axioms Projection.Clock.Weak.left_eval
#print axioms Projection.Clock.Weak.right_eval
#print axioms Projection.Clock.Weak.equation
