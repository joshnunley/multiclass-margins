import Pursuit.WeakRule
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! Pass the closed similarity constraints and moving diagonal to
the limit together. Compactness uses bounded entries on the entire
countable array, with the topology of pointwise convergence. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock.Weak

def constraint := {z : ℝ × Table | Similarity z.2 z.1}

theorem constraint_closed : IsClosed constraint := by
  have e : constraint = {z : ℝ × Table | ∀ i, z.2 i i = z.1} ∩
      {z : ℝ × Table | ∀ i j, z.2 i j = z.2 j i} ∩
      {z : ℝ × Table | ∀ i j k, min (z.2 i j) (z.2 i k) ≤ z.2 j k} := by
    ext z
    exact ⟨fun h => ⟨⟨h.diag,h.symm⟩,h.ultr⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  simp only [e,ofPred_forall]
  refine ((isClosed_iInter (fun _ => isClosed_eq ?_ continuous_fst)).inter
    (isClosed_iInter (fun _ => isClosed_iInter fun _ => isClosed_eq ?_ ?_))).inter
      (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter
        fun _ => isClosed_le ?_ ?_)
  all_goals fun_prop

theorem similarity_meas (r : ℝ) : Measurable (fun z => Similarity z r) :=
  measurableSet_setOfPred.mp (measurable_prodMk_left constraint_closed.measurableSet)

def fixed (r : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac r,inferInstance⟩

theorem full (r : ℝ) (μ : ProbabilityMeasure Table) :
    (∀ᵐ z ∂(μ : Measure Table), Similarity z r) ↔
      ((fixed r).prod μ : Measure (ℝ × Table)) constraint = 1 := by
  rw [ae_iff_prob_eq_one (similarity_meas r),ProbabilityMeasure.toMeasure_prod]
  change _ ↔ (Measure.prod (Measure.dirac r) (μ : Measure Table)) constraint = 1
  rw [Measure.dirac_prod,Measure.map_apply measurable_prodMk_left constraint_closed.measurableSet]
  rfl

variable {μ : ProbabilityMeasure Table} {m : ℕ → ProbabilityMeasure Table} {r : ℝ} {c : ℕ → ℝ}

theorem preserve (hm : Tendsto m atTop (𝓝 μ)) (hc : Tendsto c atTop (𝓝 r))
    (h : ∀ k, ∀ᵐ z ∂(m k : Measure Table), Similarity z (c k)) :
    ∀ᵐ z ∂(μ : Measure Table), Similarity z r := by
  have d : Tendsto (fun k => fixed (c k)) atTop (𝓝 (fixed r)) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simp only [fixed,ProbabilityMeasure.coe_mk,integral_dirac]
    exact (f.continuous.tendsto _).comp hc
  have e : Tendsto (fun k => (fixed (c k)).prod (m k)) atTop (𝓝 ((fixed r).prod μ)) :=
    (ProbabilityMeasure.continuous_prod.tendsto _).comp (d.prodMk_nhds hm)
  have s := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto e constraint_closed
  have a (k) := (full _ _).mp (h k)
  simp_rw [a,limsup_const] at s
  exact (full _ _).mpr (le_antisymm prob_le_one s)

theorem compact (h : ∀ k, ∀ᵐ z ∂(m k : Measure Table), z ∈ Icc 0 1) :
    ∃ μ : ProbabilityMeasure Table, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (m ∘ φ) atTop (𝓝 μ) := by
  have a : IsCompact (closure (range m)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    refine ⟨Icc 0 1,isCompact_Icc,?_⟩
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    exact (ae_iff.mp (h k)).le.trans bot_le
  obtain ⟨z,_,φ,p,q⟩ := a.tendsto_subseq (x:=m) fun k => subset_closure (mem_range_self k)
  exact ⟨z,φ,p,q⟩

end Projection.Clock.Weak
#print axioms Projection.Clock.Weak.constraint_closed
#print axioms Projection.Clock.Weak.preserve
#print axioms Projection.Clock.Weak.compact
