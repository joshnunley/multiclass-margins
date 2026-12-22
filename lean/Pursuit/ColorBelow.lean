import Pursuit.ColorBias
/-! Below the selected cut no branching is allowed to change the
potential. The same bare kernels and path weights are retained. -/
open MeasureTheory ProbabilityTheory
noncomputable section
namespace Projection.Cascade.Color
variable {B J P : Type} [MeasurableSpace B] [MeasurableSpace P]
    {a : Shape B J} {t : ℝ}

def flat (r : P → ℝ) (m : Measurable r) (b : ∀ p, |r p| ≤ |t|) :
    Run endTree P t :=
  let q : RowScore P Unit |t| :=
    ⟨fun z => r z.1,m.comp measurable_fst,fun z => b z.1,abs_nonneg _⟩
  { A := Unit
    d := q.root (Measure.dirac ())
    bare := rfl
    mass := rfl
    f := fun _ z => r z.1.1
    g := Grown.tip q
    agree := agrees_tip _ q q.h }

theorem Built.constantRun (h : Built a) (r : P → ℝ) (m : Measurable r) (b : ∀ p, |r p| ≤ |t|) :
    ∃ z : Run a P t, (∀ p, z.d.energy p = r p) ∧ ∀ j p y v, z.f j ((p,y),v) = r p := by
  induction h generalizing P with
  | tip =>
    exact ⟨flat r m b,fun p => constant (Measure.dirac ()) zero_lt_one (r p),fun _ _ _ _ => rfl⟩
  | @node B J _ _ _ _ a _ e ih =>
    obtain ⟨y,he,hf⟩ := ih (fun p : P × Unit => r p.1) (m.comp measurable_fst) (fun p => b p.1)
    obtain ⟨k,_,hk⟩ := y.raw e (Kernel.const P (Measure.dirac ()))
    refine ⟨y.next e k hk,?_,?_⟩
    · intro p
      change up e.s (k.mark p) (fun x => y.d.energy (p,x)) = r p
      simp_rw [he]
      exact constant _ e.pos _
    rintro ⟨i,j⟩ p x v
    exact hf j (p,(x i).1.1) (x i).1.2 v

end Projection.Cascade.Color
#print axioms Projection.Cascade.Color.Built.constantRun
