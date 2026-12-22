import Pursuit.RankSeparate
import Pursuit.SignAttachment
/-! Give the bare grid by its actual ordered branching structure,
without any sampling or mark independence conditions. A selected cut
can lie at the top or inside every child at the same depth. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade.Color
open Projection.Clock.Sign
variable {B J : Type} [MeasurableSpace B]

structure Shape (B J : Type) [MeasurableSpace B] where
  cap : ℝ
  μ : Measure B
  w : J → B → ℝ
  mass : B → ℝ
  dist : J → J → ℕ

def endTree : Shape Unit Unit := ⟨1,Measure.dirac (),fun _ _ => 1,fun _ => 1,fun _ _ => 0⟩

structure Layer (a : Shape B J) where
  s : ℝ
  pos : 0 < s
  lt : s < a.cap
  src : Rank.Source s
  law : Measure (Cloud B)
  [prob : IsProbabilityMeasure law]
  process : Process s a.μ law

attribute [instance] Layer.prob
variable {a : Shape B J}
def Layer.tree (e : Layer a) : Shape (Cloud B) (ℕ × J) :=
  ⟨e.s,e.law,paths a.w,fun x => total x a.mass,depth a.dist⟩

inductive Built : {B J : Type} → [MeasurableSpace B] → Shape B J → Prop
  | tip : Built endTree
  | node {B J : Type} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
      [Countable J] {a : Shape B J} (h : Built a) (e : Layer a) : Built e.tree

inductive Chosen : {B J : Type} → [MeasurableSpace B] → Shape B J → ℝ → ℕ → (J → ℕ) → Prop
  | here {B J : Type} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
      [Countable J] {a : Shape B J} (h : Built a) (e : Layer a) :
      Chosen e.tree e.s 1 Prod.fst
  | down {B J : Type} [MeasurableSpace B] [StandardBorelSpace B] [Nonempty B]
      [Countable J] {a : Shape B J} {s : ℝ} {k : ℕ} {u : J → ℕ}
      (h : Chosen a s k u) (e : Layer a) :
      Chosen e.tree s (k+1) (fun z => Nat.pair z.1 (u z.2))

variable {s t : ℝ} {k : ℕ} {u : J → ℕ}

theorem Chosen.address (h : Chosen a s k u) (i j : J) :
    u i = u j ↔ k ≤ a.dist i j := by
  induction h with
  | here =>
    by_cases e : i.1 = j.1 <;> simp [Layer.tree,depth,e]
  | down _ _ ih =>
    by_cases e : i.1 = j.1 <;> simp [Layer.tree,depth,e,Nat.pair_eq_pair,ih]

structure Run (a : Shape B J) (P : Type) [MeasurableSpace P] (t : ℝ) where
  A : Type
  [ms : MeasurableSpace A]
  [std : StandardBorelSpace A]
  [ne : Nonempty A]
  d : Family P A B a.cap
  bare : d.bare = a.μ
  mass : d.mass = a.mass
  f : J → (P × A) × Unit → ℝ
  g : Grown (Measure.dirac ()) |t| d a.w f
  agree : Agrees (Measure.dirac ()) d a.w f a.dist f

attribute [instance] Run.ms Run.std Run.ne

variable {P X : Type} [MeasurableSpace P] [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace B] [Nonempty B] [Countable J]
    (y : Run a (P × X) t) (e : Layer a)

def Run.next (r : RawLevel y.d e.s) (h : r.weights = e.law) : Run e.tree P t where
  A := Cloud (X × y.A)
  d := build (r.level y.g) (Classical.choice sorter_exists)
  bare := h
  mass := by
    change (fun x => total x y.d.mass) = fun x => total x a.mass
    rw [y.mass]
  f := scores y.f
  g := y.g.prepend r
  agree := y.agree.node (r.level y.g) (Classical.choice sorter_exists)

omit [Countable J] in
theorem Run.raw (K : Kernel P X) [IsMarkovKernel K] :
    ∃ r : RawLevel y.d e.s, r.mark = K ∧ r.weights = e.law := by
  obtain ⟨r,h⟩ := Rank.raw y.g e.pos K e.src e.lt
  have p : Process e.s y.d.bare e.law := by rw [y.bare]; exact e.process
  exact ⟨⟨e.pos,e.lt,r.mark,r.first,r.last,e.law,r.prior,r.post,p⟩,h,rfl⟩

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.Chosen.address
#print axioms Projection.Cascade.Color.Run.next
#print axioms Projection.Cascade.Color.Run.raw
