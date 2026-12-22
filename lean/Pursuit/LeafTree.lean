import Pursuit.LeafScore
/-! Legal trees use exactly the terminal and level constructors. Paths
are nested pairs of natural child indices ending in a singleton. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P V A B X J : Type} [MeasurableSpace P] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {c s t : ℝ}

def paths (w : J → B → ℝ) (i : ℕ × J) (b : Cloud B) :=
  Real.exp (b i.1).2 * w i.2 (b i.1).1

def scores (f : J → ((P × X) × A) × V → ℝ) (i : ℕ × J)
    (z : (P × Cloud (X × A)) × V) :=
  f i.2 (((z.1.1,(z.1.2 i.1).1.1),(z.1.2 i.1).1.2),z.2)

inductive Grown (ν : Measure V) [IsProbabilityMeasure ν] (c : ℝ) :
    {P A B J : Type} → [MeasurableSpace P] → [MeasurableSpace A] → [MeasurableSpace B] →
    {t : ℝ} → Family P A B t → (J → B → ℝ) → (J → (P × A) × V → ℝ) → Prop
  | tip {P : Type} [MeasurableSpace P] (r : RowScore P V c) :
      Grown ν c (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2))
  | node {P A B X J : Type} [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace B]
      [MeasurableSpace X] [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
      [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
      {s t : ℝ} {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}
      (child : Grown ν c d w f) (h : Level d s) (D : Sorter (X × A)) :
      Grown ν c (build h D) (paths w) (scores f)

def leafValue (ν : Measure V) (f : J → (P × A) × V → ℝ) (i : J) (z : P × A) :=
  ∫ v, Real.exp (f i (z,v)) ∂ν

structure Valid (ν : Measure V) (c : ℝ) (d : Family P A B t) (w : J → B → ℝ)
    (f : J → (P × A) × V → ℝ) : Prop where
  nonneg : ∀ i b, 0 ≤ w i b
  m : ∀ i, Measurable (w i)
  bare : ∀ᵐ b ∂d.bare, (∑' i, w i b) = d.mass b
  mf : ∀ i, Measurable (f i)
  abs : ∀ i z, |f i z| ≤ c
  energy : ∀ p, |d.energy p| ≤ c
  old : ∀ p, ∀ᵐ a ∂d.original p,
    (∑' i, w i (d.forget a) * leafValue ν f i (p,a)) = d.weighted p a

theorem valid_tip (ν : Measure V) [IsProbabilityMeasure ν] (r : RowScore P V c) :
    Valid ν c (r.root ν) (fun (_ : Unit) _ => 1) (fun _ z => r.h (z.1.1,z.2)) where
  nonneg := fun _ _ => zero_le_one
  m := fun _ => measurable_const
  bare := Eventually.of_forall fun _ => by simp [RowScore.root,leaf]
  mf := fun _ => r.meas.comp (measurable_fst.fst.prodMk measurable_snd)
  abs := fun _ z => r.bound (z.1.1,z.2)
  energy := r.abs ν
  old := fun p => Eventually.of_forall fun a => by
    cases a
    rw [r.term ν p]
    simp [leafValue]

theorem flatten {w : ℕ × J → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : 0 < b)
    (e : ∀ i, (∑' j, w (i,j)) = a i) (h : (∑' i, a i) = b) : (∑' i, w i) = b := by
  have hs {I : Type} {g : I → ℝ} {u : ℝ} (hu : 0 < u) (he : (∑' i, g i) = u) : Summable g := by
    by_contra hn
    exact hu.ne (by rw [←he,tsum_eq_zero_of_not_summable hn])
  have he : Summable w := (summable_prod_of_nonneg hw).mpr
    ⟨fun i => hs (ha i) (e i),by simp_rw [e]; exact hs hb h⟩
  rw [he.tsum_prod]
  simp_rw [e]
  exact h

end Projection.Cascade
#print axioms Projection.Cascade.valid_tip
#print axioms Projection.Cascade.flatten
