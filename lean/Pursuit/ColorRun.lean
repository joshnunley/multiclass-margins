import Pursuit.ColorSplit
/-! Assemble the two independent sign representations at any selected
level of the specified finite tree. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade.Color
open Projection.Clock.Sign
variable {B J P : Type} [MeasurableSpace B] [MeasurableSpace P] {a : Shape B J}
    {s t : ℝ} {k : ℕ} {u : J → ℕ}

structure Paint (a : Shape B J) (s : ℝ) (u : J → ℕ) (P : Type) [MeasurableSpace P] (t : ℝ) where
  y : Run a P t
  g : y.A → Coins
  prior : ∀ p, MeasurePreserving (fun z => (y.d.forget z,g z)) (y.d.original p)
    (y.d.bare.prod (signs 0))
  post : ∀ p, MeasurePreserving (fun z => (y.d.forget z,g z)) (y.d.tilted p)
    (y.d.bare.prod (signs (t*s)))
  value : ∀ j p z v, y.f j ((p,z),v) = score t (g z (u j))

section
variable [StandardBorelSpace B] [Nonempty B] [Countable J]

theorem here (h : Built a) (e : Layer a) (t : ℝ) : Nonempty (Paint e.tree e.s Prod.fst P t) := by
  obtain ⟨y,he,hf⟩ := h.constantRun (t:=t) (fun z : P × Bool => score t z.2)
    ((measurable_of_countable (score t)).comp measurable_snd) (fun _ => by simp [score,abs_mul])
  obtain ⟨r,hr,hb⟩ := y.raw e (Kernel.const P (coin 0))
  refine ⟨⟨y.next e r hb,top,?_,?_,?_⟩⟩
  · intro p
    have a := r.prior p
    rw [hr,Kernel.const_apply] at a
    exact split_top e.src e.pos a r.unmarked (fun x => y.d.old_law (p,x))
  · intro p
    have a := r.post p
    rw [hr,Kernel.const_apply,show (fun x => y.d.energy (p,x)) = score t from
      funext fun _ => he _,tilted e.pos] at a
    exact split_top e.src e.pos a r.unmarked (fun x => y.d.new_law (p,x))
  rintro ⟨i,j⟩ p z v
  exact hf j (p,(z i).1.1) (z i).1.2 v

theorem deeper (q : Paint a s u (P × Unit) t) (e : Layer a) :
    Nonempty (Paint e.tree s (fun z => Nat.pair z.1 (u z.2)) P t) := by
  obtain ⟨r,_,hb⟩ := q.y.raw e (Kernel.const P (Measure.dirac ()))
  refine ⟨⟨q.y.next e r hb,below q.g,?_,?_,?_⟩⟩
  · intro p
    exact split_lower e.src e.pos (r.prior p) r.unmarked (fun x => q.prior (p,x))
  · intro p
    have : IsProbabilityMeasure (law e.s (r.mark p) (fun x => q.y.d.energy (p,x))) :=
      ((r.level q.y.g).fin p).probability
    exact split_lower e.src e.pos (r.post p) r.unmarked (fun x => q.post (p,x))
  rintro ⟨i,j⟩ p z v
  change q.y.f j (((p,(z i).1.1),(z i).1.2),v) = score t (below q.g z (Nat.pair i (u j)))
  rw [q.value]
  exact congrArg (score t) (at_pair (fun m => q.g (z m).1.2) i (u j)).symm

end

theorem Chosen.paint (h : Chosen a s k u) (P : Type) [MeasurableSpace P] (t : ℝ) :
    Nonempty (Paint a s u P t) := by
  induction h generalizing P with
  | here h e => exact Color.here h e t
  | down _ e ih => exact deeper (ih (P × Unit)).some e

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.here
#print axioms Projection.Cascade.Color.deeper
#print axioms Projection.Cascade.Color.Chosen.paint
