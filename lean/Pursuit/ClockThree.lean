import Pursuit.ClockArray
import Pursuit.ClockTangent
/-! The very same clock used for insertion supplies the two k=2 laws
needed in the tangent equation. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered

namespace UniformGG
variable (u : UniformGG)

abbrev s (w : u.Ψ) := u.V w 0 1
abbrev a (w : u.Ψ) := u.V w 0 2
abbrev b (w : u.Ψ) := u.V w 1 2

theorem two (i : Fin 2) :
    PairRule u.σ uniform u.s (fun w => u.V w i 2) := by
  have hx : MeasurePreserving u.s u.σ uniform := u.edge 0 1 (by decide)
  refine ⟨hx.measurable,(u.edge i 2 (by omega)).measurable,?_⟩
  intro A B hA hB
  let C := {x : Square 2 | x (0,1) ∈ A}
  have hm : MeasurableSet C := measurable_pi_apply _ hA
  have e := u.gg.insert 2 C hm i B hB
  have eq : u.σ.map (panels u.V 2) C = uniform A := by
    rw [Measure.map_apply (u.gg.meas 2) hm]
    exact (Measure.map_apply hx.measurable hA).symm.trans (congrArg (· A) hx.map_eq)
  have edge (i j : Fin 2) (ne : i ≠ j) :
      u.σ.map (panels u.V 2) (C ∩ {x | x (i,j) ∈ B}) = uniform (A ∩ B) := by
    have ht : MeasurableSet {x : Square 2 | x (i,j) ∈ B} := measurable_pi_apply _ hB
    rw [Measure.map_apply (u.gg.meas 2) (hm.inter ht)]
    refine Eq.trans (measure_congr ?_) ((Measure.map_apply hx.measurable (hA.inter hB)).symm.trans
      (congrArg (· (A ∩ B)) hx.map_eq))
    filter_upwards [u.gg.similarity] with w hw
    have hr : panels u.V 2 w (i,j) = u.s w := by
      fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · rfl
      · exact hw.symm 1 0
      exact (ne rfl).elim
    apply propext
    exact and_congr Iff.rfl (hr ▸ Iff.rfl)
  unfold sectionMass at e
  rw [eq,Fin.sum_univ_two] at e
  fin_cases i
  · simpa [edge 0 1 (by decide)] using! e
  · simpa [edge 1 0 (by decide)] using! e

theorem triangle : Triangle u.σ u.s u.a u.b := by
  refine ⟨u.two 0,u.two 1,?_⟩
  filter_upwards [u.gg.similarity] with w h
  have e := h.ultr 1 0 2
  have f := h.ultr 2 0 1
  rw [h.symm 1 0] at e
  rw [h.symm 2 0,h.symm 2 1] at f
  exact ⟨h.ultr 0 1 2,e,f⟩

end UniformGG
end Projection.Clock
#print axioms Projection.Clock.UniformGG.two
#print axioms Projection.Clock.UniformGG.triangle
