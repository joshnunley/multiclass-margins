import Pursuit.PoissonLaw
/-! Equality of finite-dimensional count laws also for overlapping sets.
This is needed for extracting the labels of the ranked points. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω Ω' E I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure E} {p : Ω → ℕ → E} {q : Ω' → ℕ → E}

namespace Cells
variable [Fintype I] [DecidableEq I] (t : I → Set E)
def cell (a : Finset I) : Set E :=
  {x | a.Nonempty ∧ ∀ i, x ∈ t i ↔ i ∈ a}

omit [Fintype I] [DecidableEq I] [MeasurableSpace E] in
theorem disjoint : Pairwise (fun i j => Disjoint (cell t i) (cell t j)) := by
  intro a b h
  apply Set.disjoint_left.mpr
  intro x ha hb
  exact h (Finset.ext fun i => (ha.2 i).symm.trans (hb.2 i))

omit [Fintype I] [DecidableEq I] in
theorem finite (ht : ∀ i, ν (t i) ≠ ∞) (a : Finset I) : ν (cell t a) ≠ ∞ := by
  by_cases h : a.Nonempty
  · obtain ⟨i,hi⟩ := h
    exact ne_top_of_le_ne_top (ht i) (measure_mono fun _ hx => (hx.2 i).mpr hi)
  · simp [cell,h]

omit [DecidableEq I] in
theorem meas (ht : ∀ i, MeasurableSet (t i)) (a : Finset I) : MeasurableSet (cell t a) := by
  by_cases h : a.Nonempty
  · rw [show cell t a = ⋂ i, {x | x ∈ t i ↔ i ∈ a} by ext; simp [cell,h]]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ a
    · simpa [hi] using ht i
    · simpa [hi,Set.compl_def] using (ht i).compl
  · simp [cell,h]

def recover (z : Finset I → ℝ≥0∞) (i : I) : ℝ≥0∞ := ∑ a, if i ∈ a then z a else 0

theorem measurable_recover : Measurable (recover (I:=I)) := by
  apply measurable_pi_lambda
  intro i
  apply Finset.measurable_sum
  intro a _
  by_cases hi : i ∈ a
  · simpa [hi] using (measurable_pi_apply (X:=fun _ : Finset I => ℝ≥0∞) a)
  · simp [hi]

omit [MeasurableSpace E] in
theorem point (x : E) (i : I) :
    (∑ a : Finset I, if i ∈ a then (cell t a).indicator (fun _ => (1:ℝ≥0∞)) x else 0) =
      (t i).indicator (fun _ => 1) x := by
  classical
  let A := Finset.univ.filter (fun i => x ∈ t i)
  have ha (j) : j ∈ A ↔ x ∈ t j := by simp [A]
  rw [Finset.sum_eq_single A]
  · by_cases h : x ∈ t i
    · have hi := (ha i).mpr h
      have hx : x ∈ cell t A := ⟨⟨i,hi⟩,fun j => (ha j).symm⟩
      rw [if_pos hi,indicator_of_mem hx,indicator_of_mem h]
    · rw [if_neg (mt (ha i).mp h),indicator_of_notMem h]
  · intro a _ h
    have hx : x ∉ cell t a := fun he => h (Finset.ext fun j => (he.2 j).symm.trans (ha j).symm)
    simp [hx]
  · simp

omit [MeasurableSpace E] in
theorem exact (x : ℕ → E) : recover (counts (cell t) x) = counts t x := by
  funext i
  unfold recover counts count
  have he (a : Finset I) : (if i ∈ a then
      ∑' j, (cell t a).indicator (fun _ => (1:ℝ≥0∞)) (x j) else 0) =
      ∑' j, if i ∈ a then (cell t a).indicator (fun _ => (1:ℝ≥0∞)) (x j) else 0 := by
    by_cases h : i ∈ a <;> simp [h]
  simp_rw [he]
  rw [← tsum_fintype (L:=.unconditional (Finset I)),ENNReal.tsum_comm]
  exact tsum_congr fun j => by rw [tsum_fintype,point]

end Cells

theorem PPP.joint (h : PPP μ ν p) (k : PPP μ' ν q) [Fintype I]
    (t : I → Set E) (ht : ∀ i, MeasurableSet (t i)) (hf : ∀ i, ν (t i) ≠ ∞) :
    μ.map (fun w => counts t (p w)) = μ'.map (fun w => counts t (q w)) := by
  classical
  have e := (h.bins (Cells.cell t) (Cells.meas t ht) (Cells.finite t hf)
    (Cells.disjoint t)).trans (k.bins _ (Cells.meas t ht) (Cells.finite t hf) (Cells.disjoint t)).symm
  have hm : Measurable (fun w => counts (Cells.cell t) (p w)) :=
    measurable_pi_lambda _ fun a => count_meas h.meas (Cells.meas t ht a)
  have hn : Measurable (fun w => counts (Cells.cell t) (q w)) :=
    measurable_pi_lambda _ fun a => count_meas k.meas (Cells.meas t ht a)
  have he := congrArg (Measure.map (Cells.recover (I:=I))) e
  rw [Measure.map_map Cells.measurable_recover hm,Measure.map_map Cells.measurable_recover hn] at he
  simpa only [Function.comp_def,Cells.exact] using he

end Projection.Cascade
#print axioms Projection.Cascade.Cells.exact
#print axioms Projection.Cascade.PPP.joint
