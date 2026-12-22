import Pursuit.ClockLaw
import Mathlib.MeasureTheory.Measure.Support
/-! Synchronization of arbitrary continuous scalar probes on support. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [TopologicalSpace X] [OpensMeasurableSpace X]
    {μ : Measure Ω} [IsFiniteMeasure μ] {ν : Measure X} [IsFiniteMeasure ν]
    {s u v : Ω → X}

theorem Ultra.small {x y z : ℝ} (h : Ultra x y z) (p : x < y) : z = x :=
  le_antisymm (le_of_not_gt fun t => (lt_min p t).not_ge h.2.2)
    ((min_eq_left p.le) ▸ h.1)

theorem Ultra.nocross {a b c d e f : ℝ} (h : Ultra a b c) (k : Ultra d e f)
    (m : Ultra ((a+d)/2) ((b+e)/2) ((c+f)/2)) (p : a < b) : d ≤ e := by
  by_contra! q
  have t := h.small p
  have l : Ultra e d f := ⟨(min_comm d e) ▸ k.1,k.2.2,k.2.1⟩
  have r := l.small q
  have j := m.1
  exact (not_lt_of_ge j) (lt_min (by linarith) (by linarith))

omit [OpensMeasurableSpace X] in
theorem in_product {x y : X} (hx : x ∈ ν.support) (hy : y ∈ ν.support) :
    (x,y) ∈ (ν.prod ν).support := by
  rw [Measure.mem_support_iff_forall]
  intro S hS
  obtain ⟨A,hA,B,hB,sub⟩ := mem_nhds_prod_iff.mp hS
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Measure.prod_prod]
  exact pos_iff_ne_zero.mpr (mul_ne_zero ((Measure.mem_support_iff_forall _).mp hx _ hA).ne'
    ((Measure.mem_support_iff_forall _).mp hy _ hB).ne')

def U (μ : Measure Ω) (s u v : Ω → X) (f : X → ℝ) :=
  ∀ᵐ w ∂μ, Ultra (f (s w)) (f (u w)) (f (v w))

theorem support_order (d : PairRule μ ν s u) {f g : X → ℝ}
    (mf : Continuous f) (mg : Continuous g)
    (h : U μ s u v f) (k : U μ s u v g) (m : U μ s u v (fun x => (f x + g x)/2))
    {x y : X} (hx : x ∈ ν.support) (hy : y ∈ ν.support) (lt : f x < f y) :
    g x ≤ g y := by
  let S := {z : X × X | f z.2 ≤ f z.1 ∨ g z.1 ≤ g z.2}
  have cl : IsClosed S :=
    (isClosed_le (mf.comp continuous_snd) (mf.comp continuous_fst)).union
      (isClosed_le (mg.comp continuous_fst) (mg.comp continuous_snd))
  have e : ∀ᵐ z ∂ν.prod ν, z ∈ S := by
    apply d.independent_ae ((measurableSet_le (mf.measurable.comp measurable_snd)
      (mf.measurable.comp measurable_fst)).union
        (measurableSet_le (mg.measurable.comp measurable_fst) (mg.measurable.comp measurable_snd)))
    filter_upwards [h,k,m] with w ha hb hc
    exact or_iff_not_imp_left.mpr fun i => ha.nocross hb hc (lt_of_not_ge i)
  have r : (x,y) ∈ S := Measure.support_subset_of_isClosed cl e (in_product hx hy)
  exact r.resolve_left lt.not_ge

end Projection.Clock
#print axioms Projection.Clock.Ultra.nocross
#print axioms Projection.Clock.in_product
#print axioms Projection.Clock.support_order
