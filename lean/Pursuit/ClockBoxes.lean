import Pursuit.ClockLaw
/-! Upper orthants determine the law of a finite real array. -/
open MeasureTheory Set Filter MeasurableSpace
noncomputable section
namespace Projection.Clock
variable {J : Type} [Finite J]

def low (n : ℕ) : J → ℝ := fun _ => -(n:ℝ)

theorem lower (x : J → ℝ) : ∃ n, low n ≤ x := by
  obtain ⟨a,h⟩ := (Set.finite_range x).bddBelow
  obtain ⟨n,hne⟩ := exists_nat_gt (-a)
  exact ⟨n,fun i => le_trans (by unfold low; linarith : low n i ≤ a) (h (mem_range_self i))⟩

theorem generate : (inferInstance : MeasurableSpace (J → ℝ)) = generateFrom (range Ici) := by
  classical
  let C : Set (Set (J → ℝ)) := range Ici
  apply le_antisymm
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    apply generateFrom_le
    rintro _ ⟨i,A,hA,rfl⟩
    have h : @Measurable (J → ℝ) ℝ (generateFrom C) _ (Function.eval i) := by
      change @Measurable (J → ℝ) ℝ (generateFrom C) (borel ℝ) (Function.eval i)
      rw [borel_eq_generateFrom_Ici ℝ]
      refine @measurable_generateFrom (J → ℝ) ℝ (generateFrom C) (range Ici) (Function.eval i) ?_
      rintro _ ⟨b,rfl⟩
      let f (n : ℕ) (j : J) := if j = i then b else low n j
      have eq : Function.eval i ⁻¹' Ici b = ⋃ n, Ici (f n) := by
        ext x
        rw [mem_iUnion]
        constructor
        · intro hx
          obtain ⟨n,hn⟩ := lower x
          refine ⟨n,fun j => ?_⟩
          by_cases e : j = i
          · subst j
            simpa [f] using (show b ≤ x i from hx)
          simpa [f,e] using hn j
        rintro ⟨n,hn⟩
        simpa [f,Function.eval] using hn i
      rw [eq]
      exact MeasurableSet.iUnion fun n => measurableSet_generateFrom (mem_range_self _)
    exact h hA
  apply generateFrom_le
  rintro _ ⟨b,rfl⟩
  rw [show Ici b = ⋂ i, {x : J → ℝ | b i ≤ x i} by ext x; simp [Pi.le_def]]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)

theorem boxes {μ ν : Measure (J → ℝ)} [IsFiniteMeasure μ] (e : ∀ x, μ (Ici x) = ν (Ici x)) :
    μ = ν := by
  apply Measure.ext_of_generateFrom_of_iUnion (range Ici) (fun n => Ici (low n)) generate
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ _
    exact ⟨x ⊔ y,Ici_inter_Ici.symm⟩
  · exact Set.eq_univ_of_forall fun x => mem_iUnion.mpr (lower x)
  · exact fun _ => mem_range_self _
  · exact fun _ => measure_ne_top _ _
  · rintro _ ⟨x,rfl⟩
    exact e x

end Projection.Clock
#print axioms Projection.Clock.generate
#print axioms Projection.Clock.boxes
