import Pursuit.Branches
/-! **The marks on the whole tree** after reweighting. The children of a vertex are independent copies.
The marks on the whole tree are independent of the masses. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P]

section many
variable {Y : Type} [MeasurableSpace Y]
theorem seq_kernel (K : Kernel P Y) [IsMarkovKernel K] : Measurable fun p => Rank.seq (K p) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS => ?_
  induction S, hS using MeasurableSpace.induction_on_inter (generateFrom_measurableCylinders (α := fun _ : ℕ => Y)).symm (isPiSystem_measurableCylinders (α := fun _ : ℕ => Y)) with
  | empty => simp
  | basic t ht =>
    obtain ⟨u, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    have e (p : P) : Rank.seq (K p) (cylinder u S) = (Measure.pi fun _ : u => K p) S := Measure.infinitePi_cylinder (μ := fun _ : ℕ => K p) hS
    simp_rw [e]
    have m : Measurable fun p => Measure.pi fun _ : u => K p := by
      refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi fun t ht => ?_
      obtain ⟨t, h, rfl⟩ := ht
      simp_rw [Measure.pi_pi]
      exact Finset.measurable_fun_prod _ fun i _ => K.measurable_coe (h i (mem_univ i))
    exact (Measure.measurable_coe hS).comp m
  | compl t ht h =>
    simp_rw [fun p => prob_compl_eq_one_sub (μ := Rank.seq (K p)) ht]
    exact h.const_sub 1
  | iUnion f hd hf h =>
    simp_rw [fun p => measure_iUnion (μ := Rank.seq (K p)) hd hf]
    exact Measurable.tsum h

open Classical in
/-- Independent copies. -/
def many (K : Kernel P Y) : Kernel P (ℕ → Y) := if _h : IsMarkovKernel K then ⟨fun p => Rank.seq (K p), seq_kernel K⟩ else 0

theorem many_apply (K : Kernel P Y) [IsMarkovKernel K] (p : P) : many K p = Rank.seq (K p) := by
  rw [many, dif_pos (inferInstanceAs (IsMarkovKernel K))]; rfl

instance many_markov (K : Kernel P Y) [IsMarkovKernel K] : IsMarkovKernel (many K) := ⟨fun p => by rw [many_apply]; infer_instance⟩
end many

/-- The marks along the branches with a common first vertex, from the marks at the first vertices and below. -/
def fanout {k : ℕ} (z : ℕ → X × ((Fin k → ℕ) → Fin k → X)) (c : Fin (k + 1) → ℕ) : Fin (k + 1) → X := Fin.cons (z (c 0)).1 ((z (c 0)).2 (Fin.tail c))

theorem fanout_meas {k : ℕ} : Measurable (fanout (X := X) (k := k)) :=
  measurable_pi_lambda _ fun c => cons_meas.comp ((measurable_pi_apply (c 0)).fst.prodMk ((measurable_pi_apply (Fin.tail c)).comp (measurable_pi_apply (c 0)).snd))

/-- The law of the marks along all branches. -/
def grove (κ : Measure X) [IsProbabilityMeasure κ] : (k : ℕ) → (Fin k → ℝ) → {P : Type} → [MeasurableSpace P] → (P × (Fin k → X) → ℝ) → Kernel P ((Fin k → ℕ) → Fin k → X)
  | 0, _, _, _, _ => Kernel.const _ (Measure.dirac fun _ => Fin.elim0)
  | k + 1, s, _, _, f => (many (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) ⊗ₖ grove κ k (Fin.tail s) (shift f))).map fanout

variable {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

theorem Tame.grove (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) :
    IsMarkovKernel (grove κ k s f) := by
  induction k generalizing P with
  | zero => rw [Gibbs.grove]; infer_instance
  | succ k ih =>
    have := hf.turn hb hs
    have := ih (s := Fin.tail s) (fun i => hs _) hf.shift
    rw [Gibbs.grove]
    exact Kernel.IsMarkovKernel.map _ fanout_meas

theorem grove_cons {k : ℕ} (s : Fin (k + 1) → ℝ) (f : P × (Fin (k + 1) → X) → ℝ) (p : P)
    [IsMarkovKernel (turn κ (s 0) (value κ k (Fin.tail s) (shift f)))] [IsMarkovKernel (grove κ k (Fin.tail s) (shift f))] :
    MeasurePreserving fanout (Rank.seq (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (grove κ k (Fin.tail s) (shift f)) p)) (grove κ (k + 1) s f p) := by
  refine ⟨fanout_meas, ?_⟩
  rw [grove, Kernel.map_apply _ fanout_meas, many_apply]
  simp only [Rank.fiber]

/-! The tree. -/
variable {A B J Y : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] {t : ℝ}

/-- The marks of the leaves with given positions. -/
def pick {k : ℕ} (e : J → Fin k → ℕ) (m : (Fin k → ℕ) → Fin k → X) (i : J) : Fin k → X := m (e i)

theorem pick_meas {k : ℕ} (e : J → Fin k → ℕ) : Measurable (pick (X := X) e) := measurable_pi_lambda _ fun i => measurable_pi_apply (e i)

/-- The marks of all leaves after reweighting. They are independent of the masses. -/
def Allfold (κ : Measure X) [IsProbabilityMeasure κ] {k : ℕ} (s : Fin k → ℝ) (d : Family P A B t) (e : J → Fin k → ℕ) (br : J → A → Fin k → X) (f : P × (Fin k → X) → ℝ) : Prop :=
  ∀ p, MeasurePreserving (fun a => (d.forget a, fun i => br i a)) (d.tilted p) (d.bare.prod ((grove κ k s f p).map (pick e)))

/-- The position of a leaf when one more level is put at the root. -/
def climb {k : ℕ} (e : J → Fin k → ℕ) (i : ℕ × J) : Fin (k + 1) → ℕ := Fin.cons i.1 (e i.2)

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X] [Nonempty A] [Nonempty B] [Nonempty X]

/-- **One more level at the root.** -/
theorem Allfold.node (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f)
    {d : Family (P × X) A B t} {e : J → Fin k → ℕ} {br : J → A → Fin k → X} (hbr : ∀ i, Measurable (br i)) (r : Allfold κ (Fin.tail s) d e br (shift f))
    (h : Level d (s 0)) (D : Sorter (X × A)) (src : Rank.Source (s 0)) (hm : ∀ p, h.mark p = κ) (he : d.energy = value κ k (Fin.tail s) (shift f)) :
    Allfold κ s (build h D) (climb e) (fun i z => (Fin.cons (z i.1).1.1 (br i.2 (z i.1).1.2) : Fin (k + 1) → X)) f := by
  have M := hf.shift.grove hb (s := Fin.tail s) fun i => hs _
  have T := hf.turn hb hs
  have G := hf.grove hb hs
  intro p
  have tr : Path.transition h true p = turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p := by
    rw [turn_apply (hf.first hb hs).1]
    change law (s 0) (h.mark p) (fun x => d.energy (p, x)) = _
    rw [hm, he]
  have mr : Measurable fun a i => br i a := measurable_pi_lambda _ hbr
  have M' : IsMarkovKernel ((grove κ k (Fin.tail s) (shift f)).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas e)
  have c := (children h D src mr (M := (grove κ k (Fin.tail s) (shift f)).map (pick e)) (fun q => by
    rw [Kernel.map_apply _ (pick_meas e)]; exact r q) p tr).2
  have k1 : MeasurePreserving (fun z : X × ((Fin k → ℕ) → Fin k → X) => (z.1, pick e z.2)) (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (grove κ k (Fin.tail s) (shift f)) p)
      (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent ((grove κ k (Fin.tail s) (shift f)).map (pick e)) p) := by
    have m : Measurable fun z : X × ((Fin k → ℕ) → Fin k → X) => (z.1, pick e z.2) := measurable_fst.prodMk ((pick_meas e).comp measurable_snd)
    refine ⟨m, Measure.ext fun U hU => ?_⟩
    rw [Measure.map_apply m hU, Measure.compProd_apply (m hU), Measure.compProd_apply hU]
    refine lintegral_congr fun x => ?_
    change _ = (grove κ k (Fin.tail s) (shift f)).map (pick e) (p, x) _
    rw [Kernel.map_apply _ (pick_meas e), Measure.map_apply (pick_meas e) (measurable_prodMk_left hU)]
    rfl
  have k2 := Rank.copies_mp k1
  have mT : Measurable fun (z : ℕ → X × (J → Fin k → X)) (i : ℕ × J) => (Fin.cons (z i.1).1 ((z i.1).2 i.2) : Fin (k + 1) → X) :=
    measurable_pi_lambda _ fun i => cons_meas.comp ((measurable_pi_apply i.1).fst.prodMk ((measurable_pi_apply i.2).comp (measurable_pi_apply i.1).snd))
  have k3 : MeasurePreserving (fun (z : ℕ → X × (J → Fin k → X)) (i : ℕ × J) => (Fin.cons (z i.1).1 ((z i.1).2 i.2) : Fin (k + 1) → X))
      (Rank.seq (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent ((grove κ k (Fin.tail s) (shift f)).map (pick e)) p)) ((grove κ (k + 1) s f p).map (pick (climb e))) := by
    refine ⟨mT, ?_⟩
    rw [← k2.map_eq, Measure.map_map mT k2.measurable, ← (grove_cons s f p).map_eq, Measure.map_map (pick_meas _) fanout_meas]
    congr 1
  have G' : IsProbabilityMeasure ((grove κ (k + 1) s f p).map (pick (climb e))) := Measure.isProbabilityMeasure_map (pick_meas _).aemeasurable
  exact ((MeasurePreserving.id _).prod k3).comp c
end Projection.Gibbs
#print axioms Projection.Gibbs.Allfold.node
