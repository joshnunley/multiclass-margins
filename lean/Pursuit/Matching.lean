import Pursuit.LeafLimit
/-! A jointly measurable event giving a path permutation.
The final identities work pointwise on this event and need no
measurable choices of permutations. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace A]

def Matches (x y : ℕ → A) : Prop :=
  (∀ i, ∀ j, x i = x j → i = j) ∧ (∀ i, ∀ j, y i = y j → i = j) ∧
  (∀ i, ∃ j, y i = x j) ∧ (∀ j, ∃ i, y i = x j)

theorem matches_meas {x y : B → ℕ → A} (hx : ∀ i, Measurable fun b => x b i)
    (hy : ∀ i, Measurable fun b => y b i) : MeasurableSet {b | Matches (x b) (y b)} := by
  have inj {z : B → ℕ → A} (hz : ∀ i, Measurable fun b => z b i) :
      MeasurableSet {b | ∀ i j, z b i = z b j → i = j} := by
    simp only [ofPred_forall,imp_iff_not_or,ofPred_or]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      (measurableSet_eq_fun (hz i) (hz j)).compl.union (MeasurableSet.const _)
  refine (inj hx).inter ((inj hy).inter (MeasurableSet.inter ?_ ?_))
  · change MeasurableSet {b | ∀ i, ∃ j, y b i = x b j}
    simp only [ofPred_forall,ofPred_exists]
    exact MeasurableSet.iInter fun i => MeasurableSet.iUnion fun j =>
      measurableSet_eq_fun (hy i) (hx j)
  · change MeasurableSet {b | ∀ j, ∃ i, y b i = x b j}
    simp only [ofPred_forall,ofPred_exists]
    exact MeasurableSet.iInter fun j => MeasurableSet.iUnion fun i =>
      measurableSet_eq_fun (hy i) (hx j)

omit [MeasurableSpace A] [StandardBorelSpace A] in
theorem Matches.equiv {x y : ℕ → A} (h : Matches x y) :
    ∃ e : Equiv.Perm ℕ, ∀ i, y i = x (e i) := by
  obtain ⟨a,b,c,d⟩ := h
  choose e he using c
  choose g hg using d
  exact ⟨⟨e,g,fun i => b _ _ ((hg _).trans (he i).symm),
    fun j => a _ _ ((he _).symm.trans (hg j))⟩,he⟩

omit [StandardBorelSpace A] in
theorem Reorder.matches {μ : Measure B} {x y : B → Cloud A} (h : Reorder μ x y) :
    ∀ᵐ b ∂μ, Matches (x b) (y b) := by
  filter_upwards [h.ranks,h.perm] with b hb hp
  obtain ⟨e,he⟩ := hp
  have a : Function.Injective (y b) :=
    fun _ _ h => StrictAnti.injective hb (congrArg Prod.snd h)
  have g (j) : y b (e.symm j) = x b j := by rw [he,e.apply_symm_apply]
  exact ⟨fun i j h => e.symm.injective (a ((g i).trans (h.trans (g j).symm))),
    fun _ _ h => a h,fun i => ⟨e i,he i⟩,fun j => ⟨e.symm j,g j⟩⟩
end Projection.Cascade
#print axioms Projection.Cascade.matches_meas
#print axioms Projection.Cascade.Matches.equiv
#print axioms Projection.Cascade.Reorder.matches
