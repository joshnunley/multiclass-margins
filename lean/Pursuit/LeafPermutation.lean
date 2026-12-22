import Pursuit.LeafOrder
/-! A one-node transformation intertwines the path weights while
retaining every terminal readout. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P A X B J V T : Type} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V] {s t : ℝ}
    {d : Family (P × X) A B t}

def descend (z : P × Cloud (X × A)) (i : ℕ) := ((z.1,(z.2 i).1.1),(z.2 i).1.2)

def altered (h : Level d s) (z : P × Cloud (X × A)) (i : ℕ) :=
  (((z.2 i).1.1, d.relabel (z.1,(z.2 i).1.1) (z.2 i).1.2),
    (z.2 i).2 + (d.energy (z.1,(z.2 i).1.1) - recursion s h.mark d.energy z.1))

theorem descend_meas (i : ℕ) :
    Measurable (fun z : P × Cloud (X × A) => descend z i) := by
  have e := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : P × Cloud (X × A) → Cloud (X × A)))
  exact (measurable_fst.prodMk e.fst.fst).prodMk e.fst.snd

theorem altered_meas (h : Level d s) (i : ℕ) : Measurable (fun z => altered h z i) := by
  have e := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : P × Cloud (X × A) → Cloud (X × A)))
  exact (e.fst.fst.prodMk (d.mr.comp (descend_meas i))).prodMk (e.snd.add
    ((d.me.comp (descend_meas i).fst).sub ((recursion_meas s h.mark d.me).comp measurable_fst)))

theorem scalar_lift {x a u v b m : ℝ} (e : u * v = Real.exp a * b) :
    Real.exp x * u * v = Real.exp m * (Real.exp (x + (a-m)) * b) := by
  rw [mul_assoc,e,←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf

variable [StandardBorelSpace A] [StandardBorelSpace X] [StandardBorelSpace B]
    [Nonempty A] [Nonempty X] [Nonempty B] {ν : Measure V}
    {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ} {ℓ : J → J → ℕ}
    {R : J → ((P × X) × A) × V → T}

theorem Aligned.joined (h : Level d s) (D : Sorter (X × A))
    {z : P × Cloud (X × A)} {e : Equiv.Perm ℕ} {g : ℕ → Equiv.Perm J}
    (he : ∀ i, (build h D).relabel z.1 z.2 i = altered h z (e i))
    (hg : ∀ i, Aligned ν d w f ℓ R (descend z i) (g i)) :
    Aligned ν (build h D) (paths w) (scores f) (depth ℓ) (branchRead R) z (join e g) := by
  refine ⟨preserves e g (fun i => (hg i).level),?_,?_,?_⟩
  · rintro ⟨i,j⟩ v
    change R (g (e i) j) (descend z (e i),v) =
      R j (descend (retag (build h D) z) i,v)
    rw [(hg (e i)).read]
    simp only [descend,retag,he,altered]
  · rintro ⟨i,j⟩ v
    change f (g (e i) j) (descend z (e i),v) =
      f j (descend (retag (build h D) z) i,v)
    rw [(hg (e i)).score]
    simp only [descend,retag,he,altered]
  · rintro ⟨i,j⟩
    change Real.exp (z.2 (e i)).2 * w (g (e i) j) (d.forget (z.2 (e i)).1.2) *
        leafValue ν f (g (e i) j) (descend z (e i)) =
      Real.exp ((build h D).energy z.1) * (Real.exp ((build h D).relabel z.1 z.2 i).2 *
        w j (d.forget ((build h D).relabel z.1 z.2 i).1.2))
    rw [he]
    exact scalar_lift (x:=(z.2 (e i)).2) (m:=(build h D).energy z.1) ((hg (e i)).weight j)
end Projection.Cascade
#print axioms Projection.Cascade.descend_meas
#print axioms Projection.Cascade.altered_meas
#print axioms Projection.Cascade.scalar_lift
#print axioms Projection.Cascade.Aligned.joined
