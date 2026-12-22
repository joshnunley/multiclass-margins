import Pursuit.WeakEquation
/-! The GG equation passes to any weak subsequential limit of laws
on the entire countable array. This requires no zero-boundary
assumptions on the tested old-panel events. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock.Weak
variable {n : ℕ} {μ : ProbabilityMeasure Table} {ν : ProbabilityMeasure ℝ}
    {m : ℕ → ProbabilityMeasure Table} {v : ℕ → ProbabilityMeasure ℝ}
    (hm : Tendsto m atTop (𝓝 μ)) (hv : Tendsto v atTop (𝓝 ν)) (i : Fin n)

include hm in
theorem linked_limit (j : ℕ) :
    Tendsto (fun k => linked (m k) i j) atTop (𝓝 (linked μ i j)) :=
  (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm (pair_cont i j))

include hm hv in
theorem fresh_limit (n : ℕ) :
    Tendsto (fun k => fresh (m k) (v k) n) atTop (𝓝 (fresh μ ν n)) := by
  have e := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm (cut_cont n)
  exact (ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp
    ((ProbabilityMeasure.continuous_prod.tendsto _).comp (e.prodMk_nhds hv))

include hm hv in
theorem closed {c : ℕ → ℝ} (h : ∀ k, GG (m k : Measure Table) id (v k) (c k)) :
    left μ i = right μ ν i := by
  have l : Tendsto (fun k => left (m k) i) atTop (𝓝 (left μ i)) :=
    (linked_limit hm i n).const_smul n
  have r : Tendsto (fun k => right (m k) (v k) i) atTop (𝓝 (right μ ν i)) := by
    refine (fresh_limit hm hv n).add (tendsto_finsetSum _ ?_)
    intro j _
    by_cases e : i = j
    · simp [e]
    simpa only [if_neg e] using linked_limit hm i j
  exact tendsto_nhds_unique l (r.congr' (Eventually.of_forall
    fun k => (equation (m k) (v k) i (h k)).symm))

include hm hv in
theorem gg {c : ℕ → ℝ} {r : ℝ} (h : ∀ k, GG (m k : Measure Table) id (v k) (c k))
    (hs : ∀ᵐ z ∂(μ : Measure Table), Similarity z r) : GG (μ : Measure Table) id ν r := by
  refine ⟨fun n => (cut_cont n).measurable,hs,?_⟩
  intro n A a j E e
  exact (left_eval μ j a e).symm.trans (by rw [closed hm hv j h,right_eval μ ν j a e])

end Projection.Clock.Weak
#print axioms Projection.Clock.Weak.fresh_limit
#print axioms Projection.Clock.Weak.closed
#print axioms Projection.Clock.Weak.gg
