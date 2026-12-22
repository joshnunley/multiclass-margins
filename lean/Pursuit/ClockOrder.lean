import Pursuit.ClockMatrix
/-! From scalar identities and ultrametricity to simultaneous matrix
and ancestry order on the entire support of a two-replica block. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Ordered
variable {ι : Type} [Fintype ι]

def read : Option (Vec ι) → Block ι → ℝ
  | none => fun z => z.2
  | some x => fun z => quad x z.1

theorem read_cont (i : Option (Vec ι)) : Continuous (read i) := by
  cases i
  · exact continuous_snd
  · exact continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)

theorem read_le {x y : Block ι} (hx : 0 ≤ x.1) (hy : 0 ≤ y.1)
    (h : ∀ i, read i x ≤ read i y) : x ≤ y :=
  ⟨quad_le hx hy (fun z => h (some z)),h none⟩

variable {Ω : Type} [MeasurableSpace Ω] [MeasurableSpace (Block ι)]
    [BorelSpace (Block ι)] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ν : Measure (Block ι)} [IsFiniteMeasure ν] {s u v : Ω → Block ι}

structure ScalarData (μ : Measure Ω) (ν : Measure (Block ι)) (s u v : Ω → Block ι) : Prop where
  rule : PairRule μ ν s u
  pos : ∀ x y : Vec ι, ∀ n : ℕ, ∀ᵐ z ∂ν, 0 ≤ (form x y z.1 ^ n).re
  scalar : ∀ i, U μ s u v (read i)
  average : ∀ i j, U μ s u v (fun x => (read i x + read j x)/2)

theorem ScalarData.ordered (d : ScalarData μ ν s u v)
    {x y : Block ι} (hx : x ∈ ν.support) (hy : y ∈ ν.support) :
    x ≤ y ∨ y ≤ x := by
  have hx' := powers_support d.pos hx
  have hy' := powers_support d.pos hy
  by_cases p : ∀ i, read i x ≤ read i y
  · exact Or.inl (read_le hx' hy' p)
  push Not at p
  obtain ⟨i,hi⟩ := p
  exact Or.inr (read_le hy' hx' fun j => support_order d.rule
    (read_cont i) (read_cont j) (d.scalar i) (d.scalar j) (d.average i j) hy hx hi)

def rankValue (x : Block ι) := x.1.trace + x.2

omit [MeasurableSpace (Block ι)] [BorelSpace (Block ι)] in
theorem rank_mono {x y : Block ι} (h : x ≤ y) : rankValue x ≤ rankValue y :=
  add_le_add (trace_inc h.1) h.2

theorem ScalarData.decode (d : ScalarData μ ν s u v)
    {x y : Block ι} (hx : x ∈ ν.support) (hy : y ∈ ν.support) :
    rankValue x ≤ rankValue y ↔ x ≤ y := by
  refine ⟨fun h => ?_,rank_mono⟩
  rcases d.ordered hx hy with l|l
  · exact l
  have tr := trace_inc l.1
  have p := l.2
  unfold rankValue at h
  have e : y = x := Prod.ext (trace_unique l.1 (by linarith)) (by linarith)
  exact le_of_eq e.symm

theorem ScalarData.unique (d : ScalarData μ ν s u v) :
    InjOn rankValue ν.support := by
  intro x hx y hy h
  exact le_antisymm ((d.decode hx hy).mp h.le) ((d.decode hy hx).mp h.ge)

end Projection.Clock
#print axioms Projection.Clock.ScalarData.ordered
#print axioms Projection.Clock.ScalarData.decode
#print axioms Projection.Clock.ScalarData.unique
