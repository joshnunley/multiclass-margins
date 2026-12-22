import Pursuit.FieldCloud
import Pursuit.PathNode
/-! **The marks along one branch and along two branches** after reweighting. The first marks are common
up to the given depth. Below it the two branches continue independently. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P]

/-- The law of the next mark after reweighting, given the common data. -/
def turn (κ : Measure X) [IsProbabilityMeasure κ] (u : ℝ) (g : P × X → ℝ) : Kernel P X :=
  (Kernel.const P κ).withDensity fun p x => ENNReal.ofReal (Real.exp (u * (g (p, x) - recursion u (Kernel.const P κ) g p)))

/-- The law of the marks along one branch. -/
def lane (κ : Measure X) [IsProbabilityMeasure κ] : (k : ℕ) → (Fin k → ℝ) → {P : Type} → [MeasurableSpace P] → (P × (Fin k → X) → ℝ) → Kernel P (Fin k → X)
  | 0, _, _, _, _ => Kernel.const _ (Measure.dirac Fin.elim0)
  | k + 1, s, _, _, f => (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) ⊗ₖ lane κ k (Fin.tail s) (shift f)).map fun z => Fin.cons z.1 z.2

/-- The law of the marks along two branches with a given common depth. -/
def lanes (κ : Measure X) [IsProbabilityMeasure κ] : (k : ℕ) → (Fin k → ℝ) → {P : Type} → [MeasurableSpace P] → (P × (Fin k → X) → ℝ) → ℕ → Kernel P ((Fin k → X) × (Fin k → X))
  | 0, _, _, _, _, _ => Kernel.const _ (Measure.dirac (Fin.elim0, Fin.elim0))
  | k + 1, s, _, _, f, 0 => lane κ (k + 1) s f ×ₖ lane κ (k + 1) s f
  | k + 1, s, _, _, f, n + 1 => (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) ⊗ₖ lanes κ k (Fin.tail s) (shift f) n).map fun z => (Fin.cons z.1 z.2.1, Fin.cons z.1 z.2.2)

variable {κ : Measure X} [IsProbabilityMeasure κ]

theorem turn_apply {u : ℝ} {g : P × X → ℝ} (hg : Measurable g) (p : P) : turn κ u g p = law u κ fun x => g (p, x) := by
  have m : Measurable (Function.uncurry fun p x => ENNReal.ofReal (Real.exp (u * (g (p, x) - recursion u (Kernel.const P κ) g p)))) :=
    ((hg.sub ((recursion_meas u (Kernel.const P κ) hg).comp measurable_fst)).const_mul _).exp.ennreal_ofReal
  exact Kernel.withDensity_apply (Kernel.const P κ) m p

theorem turn_markov {u : ℝ} {g : P × X → ℝ} (hg : Measurable g) (h : ∀ p, FiniteStep u κ fun x => g (p, x)) : IsMarkovKernel (turn κ u g) :=
  ⟨fun p => by rw [turn_apply hg]; exact (h p).probability⟩

variable {b : X → ℝ}
/-- The first step of the recursion is finite. -/
theorem Tame.first (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) :
    Measurable (value κ k (Fin.tail s) (Gibbs.shift f)) ∧ ∀ p, FiniteStep (s 0) κ fun x => value κ k (Fin.tail s) (Gibbs.shift f) (p, x) := by
  obtain ⟨C, hC⟩ := value_ok hb k (Fin.tail s) fun i => hs _
  obtain ⟨m, e⟩ := hC hf.shift
  exact ⟨m, fun p => (hb.step (hs 0) (m.comp measurable_prodMk_left) (a := a p + C) fun x => (e (p, x)).trans (by simp only; linarith)).1⟩

theorem Tame.turn (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) :
    IsMarkovKernel (turn κ (s 0) (value κ k (Fin.tail s) (Gibbs.shift f))) :=
  turn_markov (hf.first hb hs).1 (hf.first hb hs).2

theorem cons_two {k : ℕ} : Measurable fun z : X × ((Fin k → X) × (Fin k → X)) => ((Fin.cons z.1 z.2.1, Fin.cons z.1 z.2.2) : (Fin (k + 1) → X) × (Fin (k + 1) → X)) :=
  (cons_meas.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (cons_meas.comp (measurable_fst.prodMk measurable_snd.snd))

theorem Tame.lane (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) :
    IsMarkovKernel (lane κ k s f) := by
  induction k generalizing P with
  | zero => rw [Gibbs.lane]; infer_instance
  | succ k ih =>
    have := hf.turn hb hs
    have := ih (s := Fin.tail s) (fun i => hs _) hf.shift
    rw [Gibbs.lane]
    exact Kernel.IsMarkovKernel.map _ cons_meas

theorem Tame.lanes (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) (n : ℕ) :
    IsMarkovKernel (lanes κ k s f n) := by
  induction k generalizing P n with
  | zero => rw [Gibbs.lanes]; infer_instance
  | succ k ih =>
    cases n with
    | zero =>
      have := hf.lane hb hs
      rw [Gibbs.lanes]; infer_instance
    | succ n =>
      have := hf.turn hb hs
      have := ih (s := Fin.tail s) (fun i => hs _) hf.shift n
      rw [Gibbs.lanes]
      exact Kernel.IsMarkovKernel.map _ cons_two

theorem lane_succ (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (p : P) :
    lane κ (k + 1) s f p = (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lane κ k (Fin.tail s) (shift f)) p).map fun z => Fin.cons z.1 z.2 := by
  have := hf.turn hb hs
  have := hf.shift.lane hb (s := Fin.tail s) fun i => hs _
  rw [lane, Kernel.map_apply _ cons_meas, Rank.fiber]

theorem lanes_succ (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (n : ℕ) (p : P) :
    lanes κ (k + 1) s f (n + 1) p = (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lanes κ k (Fin.tail s) (shift f) n) p).map
      fun z => (Fin.cons z.1 z.2.1, Fin.cons z.1 z.2.2) := by
  have := hf.turn hb hs
  have := hf.shift.lanes hb (s := Fin.tail s) (fun i => hs _) n
  rw [lanes, Kernel.map_apply _ cons_two, Rank.fiber]

theorem lanes_zero (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (p : P) :
    lanes κ (k + 1) s f 0 p = (lane κ (k + 1) s f p).prod (lane κ (k + 1) s f p) := by
  have := hf.lane hb hs
  rw [lanes, Kernel.prod_apply]

/-! The tree. -/
variable {A B J Y : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace Y] {t : ℝ}

/-- The marks of one leaf and of two leaves after reweighting. They are independent of the masses. -/
structure Twofold (κ : Measure X) [IsProbabilityMeasure κ] {k : ℕ} (s : Fin k → ℝ) (d : Family P A B t) (dist : J → J → ℕ) (br : J → A → Fin k → X) (f : P × (Fin k → X) → ℝ) : Prop where
  one : ∀ p i, MeasurePreserving (fun a => (d.forget a, br i a)) (d.tilted p) (d.bare.prod (lane κ k s f p))
  two : ∀ p i j, MeasurePreserving (fun a => (d.forget a, (br i a, br j a))) (d.tilted p) (d.bare.prod (lanes κ k s f (dist i j) p))

/-- A component that is independent of an observable at every history stays independent of the history and the observable. -/
theorem mix_mark {β : Measure B} [IsProbabilityMeasure β] {σ : Measure X} [IsProbabilityMeasure σ] {K : Kernel X A} [IsMarkovKernel K] {M : Kernel X Y} [IsMarkovKernel M]
    {F : A → B} {r : A → Y} (mF : Measurable F) (mr : Measurable r) (e : ∀ x, MeasurePreserving (fun a => (F a, r a)) (K x) (β.prod (M x))) :
    MeasurePreserving (fun y : X × A => (F y.2, (y.1, r y.2))) (σ ⊗ₘ K) (β.prod (σ ⊗ₘ M)) := by
  have m : Measurable fun y : X × A => (F y.2, (y.1, r y.2)) := (mF.comp measurable_snd).prodMk (measurable_fst.prodMk (mr.comp measurable_snd))
  refine ⟨m, (Measure.prod_eq fun S U hS hU => ?_).symm⟩
  rw [Measure.map_apply m (hS.prod hU), Measure.compProd_apply (m (hS.prod hU)), Measure.compProd_apply hU, ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hU)]
  refine lintegral_congr fun x => ?_
  have h := congrArg (fun ν : Measure (B × Y) => ν (S ×ˢ (Prod.mk x ⁻¹' U))) (e x).map_eq
  rw [Measure.map_apply (e x).measurable (hS.prod (measurable_prodMk_left hU)), Measure.prod_prod] at h
  exact h

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X] [Nonempty A] [Nonempty B] [Nonempty X]

/-- All children of the root after reweighting. -/
theorem children {d : Family (P × X) A B t} {u : ℝ} (h : Level d u) (D : Sorter (X × A)) (src : Rank.Source u) {r : A → Y} (mr : Measurable r) {M : Kernel (P × X) Y} [IsMarkovKernel M]
    (e : ∀ q, MeasurePreserving (fun a => (d.forget a, r a)) (d.tilted q) (d.bare.prod (M q))) (p : P) {σ : Measure X} [IsProbabilityMeasure σ] (hσ : Path.transition h true p = σ) :
    MeasurePreserving (fun y : X × A => (d.forget y.2, (y.1, r y.2))) (σ ⊗ₘ atParent d.tilted p) (d.bare.prod (σ ⊗ₘ atParent M p)) ∧
    MeasurePreserving (fun z : Cloud (X × A) => ((build h D).forget z, fun n => ((z n).1.1, r (z n).1.2))) ((build h D).tilted p)
      ((build h D).bare.prod (Rank.seq (σ ⊗ₘ atParent M p))) := by
  subst hσ
  have a := mix_mark (σ := Path.transition h true p) (K := atParent d.tilted p) (M := atParent M p) d.measurable mr fun x => e (p, x)
  have q := Rank.separate (g := fun y : X × A => (y.1, r y.2)) (f := fun y : X × A => d.forget y.2) src h.pos (Path.process h true D p) h.unmarked a
  exact ⟨a, q⟩

theorem seq_eval {μ : Measure Y} [IsProbabilityMeasure μ] (n : ℕ) : MeasurePreserving (fun z : ℕ → Y => z n) (Rank.seq μ) μ :=
  ⟨measurable_pi_apply n, Measure.infinitePi_map_eval _ n⟩

/-- **One more level at the root.** -/
theorem Twofold.node (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f)
    {d : Family (P × X) A B t} {dist : J → J → ℕ} {br : J → A → Fin k → X} (hbr : ∀ i, Measurable (br i)) (r : Twofold κ (Fin.tail s) d dist br (shift f))
    (h : Level d (s 0)) (D : Sorter (X × A)) (src : Rank.Source (s 0)) (hm : ∀ p, h.mark p = κ) (he : d.energy = value κ k (Fin.tail s) (shift f)) :
    Twofold κ s (build h D) (depth dist) (fun i z => (Fin.cons (z i.1).1.1 (br i.2 (z i.1).1.2) : Fin (k + 1) → X)) f := by
  have M1 := hf.shift.lane hb (s := Fin.tail s) fun i => hs _
  have M2 (n : ℕ) := hf.shift.lanes hb (s := Fin.tail s) (fun i => hs _) n
  have T := hf.turn hb hs
  have tr (p : P) : Path.transition h true p = turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p := by
    rw [turn_apply (hf.first hb hs).1]
    change law (s 0) (h.mark p) (fun x => d.energy (p, x)) = _
    rw [hm, he]
  have L (p : P) : MeasurePreserving (fun z : X × (Fin k → X) => (Fin.cons z.1 z.2 : Fin (k + 1) → X))
      (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lane κ k (Fin.tail s) (shift f)) p) (lane κ (k + 1) s f p) := ⟨cons_meas, (lane_succ hb hs hf p).symm⟩
  refine ⟨fun p i => ?_, fun p i j => ?_⟩
  · have c := (children h D src (hbr i.2) (M := lane κ k (Fin.tail s) (shift f)) (fun q => r.one q i.2) p (tr p)).2
    exact ((MeasurePreserving.id _).prod ((L p).comp (seq_eval i.1))).comp c
  · obtain ⟨m, i⟩ := i
    obtain ⟨n, j⟩ := j
    have mr : Measurable fun z => (br i z, br j z) := (hbr i).prodMk (hbr j)
    obtain ⟨c1, c⟩ := children h D src mr (M := lanes κ k (Fin.tail s) (shift f) (dist i j)) (fun q => r.two q i j) p (tr p)
    by_cases e : m = n
    · subst e
      rw [show depth dist (m, i) (m, j) = dist i j + 1 by simp [depth]]
      have L' : MeasurePreserving (fun z : X × ((Fin k → X) × (Fin k → X)) => ((Fin.cons z.1 z.2.1, Fin.cons z.1 z.2.2) : (Fin (k + 1) → X) × (Fin (k + 1) → X)))
        (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lanes κ k (Fin.tail s) (shift f) (dist i j)) p) (lanes κ (k + 1) s f (dist i j + 1) p) :=
        ⟨cons_two, (lanes_succ hb hs hf _ p).symm⟩
      exact ((MeasurePreserving.id _).prod (L'.comp (seq_eval m))).comp c
    · rw [show depth dist (m, i) (n, j) = 0 by simp [depth, e], lanes_zero hb hs hf]
      have side {g : (Fin k → X) × (Fin k → X) → Fin k → X} (hg : Measurable g) {l : J} (hl : ∀ z, g (br i z, br j z) = br l z) :
          MeasurePreserving (fun z : X × ((Fin k → X) × (Fin k → X)) => (Fin.cons z.1 (g z.2) : Fin (k + 1) → X))
            (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lanes κ k (Fin.tail s) (shift f) (dist i j)) p) (lane κ (k + 1) s f p) := by
        have mg : Measurable fun z : X × ((Fin k → X) × (Fin k → X)) => (Fin.cons z.1 (g z.2) : Fin (k + 1) → X) := cons_meas.comp (measurable_fst.prodMk (hg.comp measurable_snd))
        have q1 := measurePreserving_snd.comp c1
        have q2 := (L p).comp (measurePreserving_snd.comp (children h D src (hbr l) (M := lane κ k (Fin.tail s) (shift f)) (fun q => r.one q l) p (tr p)).1)
        refine ⟨mg, ?_⟩
        rw [← q1.map_eq, Measure.map_map mg q1.measurable, ← q2.map_eq]
        congr 1
        funext z
        simp only [Function.comp_apply, hl]
      have pr := ((side measurable_fst fun _ => rfl).prod (side measurable_snd fun _ => rfl)).comp (Path.two (μ := turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lanes κ k (Fin.tail s) (shift f) (dist i j)) p) e)
      exact ((MeasurePreserving.id _).prod pr).comp c
end Projection.Gibbs
#print axioms Projection.Gibbs.Twofold.node
