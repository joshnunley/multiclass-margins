import Pursuit.PathBranch
/-! The recursion producing the single and paired test laws.
At a split multiply the two independently averaged continuations.
At a shared child average the same pair at depth reduced by one. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Path
variable {P X A B J : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] {s t : ℝ}
  {d : Family (P × X) A B t}
  {u : Bool} {H : (P × X) × A → Labels J} {ℓ : J → J → ℕ}
  {y : One (P × X)} {q : Pair (P × X)}
  (r : Law d u ℓ H y q) (h : Level d s) (p : P)

def first (p : P) (H : (P × X) × A → Labels J) (i : J) (a : X × A) :=
  (atMark p H a i).1
def second (p : P) (H : (P × X) × A → Labels J) (i : J) (a : X × A) :=
  (atMark p H a i).2

include r
theorem first_meas (i : J) : Measurable (first p H i) :=
  ((measurable_pi_apply i).comp (atMark_meas p r.meas)).fst

theorem second_meas (i : J) : Measurable (second p H i) :=
  ((measurable_pi_apply i).comp (atMark_meas p r.meas)).snd

theorem first_mean (i : J) :
    (∫⁻ a, first p H i a ∂chain h p u) = (advance (transition h u) y p).1 := by
  rw [Measure.lintegral_compProd (first_meas r p i)]
  exact lintegral_congr (fun x => r.fst (p,x) i)

theorem second_mean (i : J) :
    (∫⁻ a, second p H i a ∂chain h p u) = (advance (transition h u) y p).2 := by
  rw [Measure.lintegral_compProd (second_meas r p i)]
  exact lintegral_congr (fun x => r.snd (p,x) i)

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X]
  (D : Sorter (X × A)) (src : Rank.Source s)

include src in
theorem Law.node :
    Law (build h D) u (depth ℓ) (extend H)
      (advance (transition h u) y) (couple (transition h u) y q) := by
  refine ⟨extend_meas r.meas,fun p => branch h D src p r,?_,?_,?_⟩
  · rintro p ⟨i,j⟩
    exact ((single h D src p u i).lintegral_comp (first_meas r p j)).trans (first_mean r h p j)
  · rintro p ⟨i,j⟩
    exact ((single h D src p u i).lintegral_comp (second_meas r p j)).trans (second_mean r h p j)
  rintro p ⟨i,a⟩ ⟨j,b⟩
  have m := first_meas r p a
  have n := second_meas r p b
  by_cases ij : i = j
  · subst j
    rw [show depth ℓ (i,a) (i,b) = ℓ a b + 1 by simp [depth]]
    refine ((single h D src p u i).lintegral_comp (m.mul n)).trans ?_
    rw [Measure.lintegral_compProd (m.mul n)]
    exact lintegral_congr (fun x => r.split (p,x) a b)
  · rw [show depth ℓ (i,a) (j,b) = 0 by simp [depth,ij]]
    have e := (two (μ:=chain h p u) ij).comp (points h D src p u)
    refine (e.lintegral_comp ((m.comp measurable_fst).mul (n.comp measurable_snd))).trans ?_
    exact (lintegral_prod_mul m.aemeasurable n.aemeasurable).trans
      (congrArg₂ (· * ·) (first_mean r h p a) (second_mean r h p b))

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.first_mean
#print axioms Projection.Cascade.Path.second_mean
#print axioms Projection.Cascade.Path.Law.node
