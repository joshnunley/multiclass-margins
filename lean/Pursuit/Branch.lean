import Pursuit.SortPoints
/-! Sort after reweighting. No noncollision premise for the shifted
points is used. Equality of all upper-tail count laws transports the
existence of a strict ordering, and the count decoder makes it measurable. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω Ω' A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
  {μ : Measure Ω} {μ' : Measure Ω'} {κ : Measure A} {s : ℝ} {f : A → ℝ}
  {p z : Ω → ℕ → A × ℝ} {q : Ω' → ℕ → A × ℝ}

theorem reorder_of_full [StandardBorelSpace A] [Nonempty A]
    (hm : ∀ i, Measurable fun w => z w i) (hf : ∀ᵐ w ∂μ, full (tails (z w))) :
    ∃ y, Reorder μ z y := by
  obtain ⟨t,ht,_,g,hg,he⟩ := code (A:=A)
  let y (w) := g (counts t (z w))
  have hy : Measurable y := hg.comp (measurable_pi_lambda _ fun i => count_meas hm (ht i))
  have h : ∀ᵐ w ∂μ, y w ∈ ranked A ∧ ∃ e : Equiv.Perm ℕ, ∀ i, y w i = z w (e i) := by
    filter_upwards [hf] with w hw
    obtain ⟨e,hr⟩ := sortable hw
    have eq : counts t (fun i => z w (e i)) = counts t (z w) := by
      funext i
      exact e.tsum_eq (fun j => (t i).indicator (fun _ => (1:ℝ≥0∞)) (z w j))
    have he' : y w = fun i => z w (e i) := by unfold y; rw [← eq,he _ hr]
    exact ⟨he'.symm ▸ hr,e,congrFun he'⟩
  exact ⟨y,fun i => (measurable_pi_apply i).comp hy,h.mono fun _ hh => hh.1,
    h.mono fun _ hh => hh.2⟩

theorem transfer_full [IsProbabilityMeasure μ] [IsProbabilityMeasure κ]
    (h : FiniteStep s κ f) (hp : PPP μ (intensity s κ) p)
    (hr : ∀ᵐ w ∂μ, p w ∈ ranked A) (hm : ∀ᵐ w ∂μ, 0 < mass (logs (p w))) :
    ∀ᵐ w ∂μ, full (tails (fun i => shift s κ f (p w i))) := by
  have := h.probability
  let t (r : ℚ) := cut (univ : Set Unit) r
  have ht (r) : MeasurableSet (t r) := MeasurableSet.univ.prod measurableSet_Ioi
  have hy := (hp.mark h.meas).move (projected _ _)
  have hx := hp.move (projected _ _)
  let x (w) := counts t (fun i => dropMark (p w i))
  let y (w) := counts t (fun i => dropMark (shift s κ f (p w i)))
  have he : μ.map y = μ.map x :=
    hy.all_counts hx t ht (fun _ => finite_tail h.pos _)
  have hmx : Measurable x := measurable_pi_lambda _ fun i => count_meas hx.meas (ht i)
  have hmy : Measurable y := measurable_pi_lambda _ fun i => count_meas hy.meas (ht i)
  have cut_eq (a : ℕ → A × ℝ) : counts t (fun i => dropMark (a i)) = tails a := by
    funext i
    unfold counts tails count
    apply tsum_congr
    intro j
    by_cases hj : (i:ℝ) < (a j).2
    · rw [indicator_of_mem (show dropMark (a j) ∈ t i from ⟨mem_univ _,hj⟩),
        indicator_of_mem (show a j ∈ cut univ i from ⟨mem_univ _,hj⟩)]
    · rw [indicator_of_notMem (show dropMark (a j) ∉ t i from fun ha => hj ha.2),
        indicator_of_notMem (show a j ∉ cut univ i from fun ha => hj ha.2)]
  have h' : ∀ᵐ w ∂μ, full (y w) := by
    rw [← ae_map_iff hmy.aemeasurable full_meas,he,ae_map_iff hmx.aemeasurable full_meas]
    filter_upwards [hr,hm] with w hr' hm'
    unfold x
    rw [cut_eq]
    exact full_old hr' hm'
  simpa only [y,cut_eq] using h'

/-- At a fixed parent obtain the actual measurable relabeling, its
tilted process law, the entire ranked weight law and the expected
logarithmic ratio. The input process is the original marked PPP. -/
theorem branch [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] (h : FiniteStep s κ f)
    (hp : PPP μ (intensity s κ) p) (hr : ∀ᵐ w ∂μ, p w ∈ ranked A)
    (hm : ∀ᵐ w ∂μ, 0 < mass (logs (p w)))
    (hi : Integrable (fun w => Real.log (mass (logs (p w)))) μ) :
    ∃ y, Reorder μ (fun w i => shift s κ f (p w i)) y ∧
      PPP μ (intensity s (law s κ f)) y ∧
      μ.map (fun w => logs (y w)) = μ.map (fun w => logs (p w)) ∧
      (∫ w, Real.log (value (p w) f) ∂μ) = up s κ f := by
  have hy := hp.mark h.meas
  obtain ⟨y,hr'⟩ := reorder_of_full hy.meas (transfer_full h hp hr hm)
  exact ⟨y,hr',hy.relabel hr'.meas hr'.perm,unchanged h hp hr' hr,
    branch_log h hp hr' hr hm hi⟩
end Projection.Cascade
#print axioms Projection.Cascade.reorder_of_full
#print axioms Projection.Cascade.transfer_full
#print axioms Projection.Cascade.branch
