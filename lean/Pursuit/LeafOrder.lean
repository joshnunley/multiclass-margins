import Pursuit.Matching
/-! Under the relabelling one permutation acts on all replicas.
Two leaves in the same child retain exactly their old shared depth. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P A X B J V T : Type} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V] {s t c : ℝ}

def depth (ℓ : J → J → ℕ) (i j : ℕ × J) : ℕ :=
  if i.1 = j.1 then ℓ i.2 j.2 + 1 else 0

def branchRead (R : J → ((P × X) × A) × V → T) (i : ℕ × J) (z : (P × Cloud (X × A)) × V) :=
  R i.2 (((z.1.1,(z.1.2 i.1).1.1),(z.1.2 i.1).1.2),z.2)

def join (e : Equiv.Perm ℕ) (g : ℕ → Equiv.Perm J) : Equiv.Perm (ℕ × J) where
  toFun := fun z => (e z.1,g (e z.1) z.2)
  invFun := fun z => (e.symm z.1,(g z.1).symm z.2)
  left_inv := by intro i; simp
  right_inv := by intro i; simp

theorem preserves (e : Equiv.Perm ℕ) (g : ℕ → Equiv.Perm J) {ℓ : J → J → ℕ}
    (h : ∀ i j k, ℓ (g i j) (g i k) = ℓ j k) (i j : ℕ × J) :
    depth ℓ (join e g i) (join e g j) = depth ℓ i j := by
  obtain ⟨i,a⟩ := i
  obtain ⟨j,b⟩ := j
  by_cases hij : i = j
  · subst j
    simp [depth,join,h]
  simp [depth,join,hij]

def retag (d : Family P A B t) (z : P × A) := (z.1,d.relabel z.1 z.2)

structure Aligned (ν : Measure V) (d : Family P A B t) (w : J → B → ℝ)
    (f : J → (P × A) × V → ℝ) (ℓ : J → J → ℕ) (R : J → (P × A) × V → T)
    (z : P × A) (π : Equiv.Perm J) : Prop where
  level : ∀ i j, ℓ (π i) (π j) = ℓ i j
  read : ∀ i v, R (π i) (z,v) = R i (retag d z,v)
  score : ∀ i v, f (π i) (z,v) = f i (retag d z,v)
  weight : ∀ i, w (π i) (d.forget z.2) * leafValue ν f (π i) z =
    Real.exp (d.energy z.1) * w i (d.shifted z)

def Agrees (ν : Measure V) (d : Family P A B t) (w : J → B → ℝ)
    (f : J → (P × A) × V → ℝ) (ℓ : J → J → ℕ) (R : J → (P × A) × V → T) : Prop :=
  ∃ E : Set (P × A), MeasurableSet E ∧ (∀ p, ∀ᵐ a ∂d.original p, (p,a) ∈ E) ∧
    ∀ z ∈ E, ∃ π, Aligned ν d w f ℓ R z π

theorem agrees_tip (ν : Measure V) [IsProbabilityMeasure ν] (r : RowScore P V c) (R : P × V → T) :
    Agrees ν (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2))
      (fun _ _ => 0) (fun _ z => R (z.1.1,z.2)) := by
  refine ⟨univ,MeasurableSet.univ,fun _ => Eventually.of_forall fun _ => mem_univ _,
    fun z _ => ⟨Equiv.refl _,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ => ?_⟩⟩
  rw [one_mul,mul_one]
  exact (r.term ν z.1).symm

end Projection.Cascade
#print axioms Projection.Cascade.preserves
#print axioms Projection.Cascade.agrees_tip
