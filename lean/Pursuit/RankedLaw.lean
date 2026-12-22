import Pursuit.Ranked
/-! Equality of the full marked, ranked law from finite count tests. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω Ω' A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
  {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure (A × ℝ)}
  {p : Ω → ℕ → A × ℝ} {q : Ω' → ℕ → A × ℝ}

theorem measurable_ranked (A : Type) [MeasurableSpace A] :
    MeasurableSet (ranked A) := by
  let t (n : ℕ) := {x : ℕ → A × ℝ | (x (n+1)).2 < (x n).2}
  have e : ranked A = ⋂ n, t n := by
    ext x
    rw [mem_iInter]
    exact ⟨fun h n => h (Nat.lt_succ_self n),fun h => strictAnti_nat_of_succ_lt h⟩
  rw [e]
  exact MeasurableSet.iInter fun n => measurableSet_lt
    (measurable_pi_apply (n+1)).snd (measurable_pi_apply n).snd

abbrev Probe := Option ℕ × ℚ

theorem code [StandardBorelSpace A] [Nonempty A] :
    ∃ t : Probe → Set (A × ℝ), (∀ i, MeasurableSet (t i)) ∧
      (∀ i, t i ⊆ cut univ i.2) ∧
      ∃ decode : (Probe → ℝ≥0∞) → ℕ → A × ℝ, Measurable decode ∧
        ∀ x ∈ ranked A, decode (counts t x) = x := by
  obtain ⟨S,hS,hs⟩ := exists_seq_separating A MeasurableSet.univ Set.univ
  let D : Option ℕ → Set A
    | none => univ
    | some n => S n
  let t (i : Probe) := cut (D i.1) i.2
  have ht (i : Probe) : MeasurableSet (t i) := by
    apply MeasurableSet.prod _ measurableSet_Ioi
    cases i.1 with
    | none => exact MeasurableSet.univ
    | some n => exact hS n
  let enc (x : ranked A) := counts t x.val
  have hm : Measurable enc := measurable_pi_lambda _ fun i =>
    count_meas (fun j => (measurable_pi_apply j).comp measurable_subtype_coe) (ht i)
  have hi : Function.Injective enc := by
    intro y z he
    apply Subtype.ext
    exact recovered y.property z.property S (fun a b => hs a (mem_univ _) b (mem_univ _))
      (fun r => congrFun he (none,r)) (fun n r => congrFun he (some n,r))
  have := (measurable_ranked A).standardBorel
  obtain ⟨g,hg,e⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (measurable_subtype_coe : Measurable (Subtype.val : ranked A → ℕ → A × ℝ)) (fun _ => inferInstance)
  refine ⟨t,ht,fun _ _ hx => ⟨mem_univ _,hx.2⟩,g,hg,fun x hx => ?_⟩
  exact congrFun e ⟨x,hx⟩

theorem PPP.ranked_law [StandardBorelSpace A] [Nonempty A] [IsFiniteMeasure μ]
    (h : PPP μ ν p) (k : PPP μ' ν q)
    (ht : ∀ r : ℚ, ν (cut univ r) ≠ ∞)
    (hp : ∀ᵐ w ∂μ, p w ∈ ranked A) (hq : ∀ᵐ w ∂μ', q w ∈ ranked A) :
    μ.map p = μ'.map q := by
  obtain ⟨t,hm,hs,g,hg,he⟩ := code (A:=A)
  have e := h.all_counts k t hm (fun i => ne_top_of_le_ne_top (ht _) (measure_mono (hs i)))
  have ha : Measurable (fun w => counts t (p w)) :=
    measurable_pi_lambda _ fun i => count_meas h.meas (hm i)
  have hb : Measurable (fun w => counts t (q w)) :=
    measurable_pi_lambda _ fun i => count_meas k.meas (hm i)
  have hh := congrArg (Measure.map g) e
  rw [Measure.map_map hg ha,Measure.map_map hg hb] at hh
  exact (Measure.map_congr (hp.mono fun _ hx => (he _ hx).symm)).trans
    (hh.trans (Measure.map_congr (hq.mono fun _ hx => he _ hx)))

end Projection.Cascade
#print axioms Projection.Cascade.code
#print axioms Projection.Cascade.PPP.ranked_law
