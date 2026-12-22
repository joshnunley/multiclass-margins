import Pursuit.ColorBelow
/-! At the cut separate the node sign from the entire bare subtree.
Above it collect the independent child strips under a fixed bijection
between pairs of natural numbers and the natural numbers. -/
open MeasureTheory ProbabilityTheory Filter Set
noncomputable section
namespace Projection.Cascade.Color
open Projection.Clock.Sign
variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

def strip (z : ℕ → Coins) : Coins := fun i => z (Nat.unpair i).1 (Nat.unpair i).2
@[simp] theorem at_pair (z : ℕ → Coins) (i j : ℕ) : strip z (Nat.pair i j) = z i j := by
  simp [strip]

theorem strip_mp (r : ℝ) : MeasurePreserving strip (Rank.seq (signs r)) (signs r) := by
  have m : Measurable strip := by unfold strip; fun_prop
  refine ⟨m,?_⟩
  have a := Measure.infinitePi_map_curry_symm (fun _ _ : ℕ => coin r)
  have b := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => coin r) Nat.pairEquiv
  refine Eq.trans ?_ b
  rw [← a,Measure.map_map (MeasurableEquiv.measurable _)
    (MeasurableEquiv.measurable _)]
  congr 1
  funext z j
  obtain ⟨⟨i,k⟩,rfl⟩ := Nat.pairEquiv.surjective j
  rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  exact at_pair z i k

variable [StandardBorelSpace B] [Nonempty B] [StandardBorelSpace A] [Nonempty A]
    {s : ℝ} {μ : Measure (Cloud (X × A))} {η : Measure (Cloud B)}
    {β : Measure B} [IsProbabilityMeasure β] {F : A → B} {r : ℝ}

def top (x : Cloud (Bool × A)) : Coins := fun i => (x i).1.1

theorem split_top (src : Rank.Source s) (hs : 0 < s)
    {K : Kernel Bool A} [IsMarkovKernel K] {ρ : Measure (Cloud (Bool × A))}
    (h : Process s (coin r ⊗ₘ K) ρ) (k : Process s β η)
    (q : ∀ i, MeasurePreserving F (K i) β) :
    MeasurePreserving (fun z => (remap (fun x => F x.2) z,top z)) ρ (η.prod (signs r)) := by
  have a := map_fiber (σ:=coin r) (T:=fun _ => F) (ν:=Kernel.const Bool β)
    ((q true).measurable.comp measurable_snd) (Eventually.of_forall fun i => q i)
  rw [Measure.compProd_const] at a
  exact Rank.separate src hs h k (Measure.measurePreserving_swap.comp a)

def below (g : A → Coins) (z : Cloud (X × A)) := strip (fun i => g (z i).1.2)

variable [StandardBorelSpace X] [Nonempty X]
theorem split_lower (src : Rank.Source s) (hs : 0 < s)
    {σ : Measure X} [IsProbabilityMeasure σ] {K : Kernel X A} [IsMarkovKernel K]
    [IsProbabilityMeasure η] (h : Process s (σ ⊗ₘ K) μ) (k : Process s β η)
    {g : A → Coins} (q : ∀ i, MeasurePreserving (fun x => (F x,g x)) (K i) (β.prod (signs r))) :
    MeasurePreserving (fun z => (remap (fun x => F x.2) z,below g z)) μ (η.prod (signs r)) := by
  have e := forget_parent (σ:=σ) (fun x => (F x,g x)) (q (Classical.arbitrary X)).measurable
    (Eventually.of_forall q)
  have m := Rank.separate (f:=fun x => F x.2) (g:=fun x => g x.2) src hs h k e
  exact ((MeasurePreserving.id η).prod (strip_mp r)).comp m

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.strip_mp
#print axioms Projection.Cascade.Color.split_top
#print axioms Projection.Cascade.Color.split_lower
