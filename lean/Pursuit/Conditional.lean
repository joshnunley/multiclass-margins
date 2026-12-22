import Pursuit.Fresh
import Pursuit.LinearGaussian
/-! Encode a finite test in the old arrays and explicit fresh linear inputs.
The Gaussian law, the continuity of the tested average and the first-moment
control are conclusions. -/
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace Projection.Replica.System
variable {l u B : ℝ} {m : ℕ} {s : System l u} {I : Type} [Fintype I]
  {c : Channel} {f : c.Test}

/-- The factor dimension and the extraction of the independent standard
inputs can vary with system size. For the frame matrix use Inputs.all_rows. -/
structure Encoding (H : s.Past I → s.New I → ℝ) (f : c.Test) where
  data : s.Past I → c.K
  J : Type
  [fin : Fintype J]
  [dec : DecidableEq J]
  M : s.Past I → Matrix c.ι J ℝ
  draw : s.Past I → s.New I → c.Θ × Vec J
  std : ∀ᵐ x ∂s.past I, MeasurePreserving (draw x) (s.innovations I)
    (c.marks.prod (stdGaussian (Vec J)))
  gram : ∀ᵐ x ∂s.past I, M x * (M x).transpose = c.S (data x)
  identity : ∀ᵐ x ∂s.past I, 
    H x =ᵐ[s.innovations I] fun y => f.f (data x) ((draw x y).1,applyMatrix (M x) (draw x y).2)

attribute [instance] Encoding.fin Encoding.dec

namespace Encoding
variable {H : s.Past I → s.New I → ℝ}
  (e : Encoding (s:=s) H f)

theorem after :
    ∀ᵐ x ∂s.past I, Integrable (H x) (s.innovations I) ∧
      (∫ y, H x y ∂s.innovations I) = f.avg (e.data x) ∧
      (∫ y, ‖H x y‖ ∂s.innovations I) = f.normTest.avg (e.data x) := by
  filter_upwards [e.std,e.gram,e.identity] with x hd hg hi
  have hp := Channel.realize (e.data x) (e.M x) hg hd
  refine ⟨(hp.integrable_comp_of_integrable (f.integrable _)).congr hi.symm,?_,?_⟩
  · rw [integral_congr_ae hi, Channel.Test.avg,← hp.map_eq,
      integral_map hp.measurable.aemeasurable (f.meas _).aestronglyMeasurable]
  · have hn : (fun y => ‖H x y‖) =ᵐ[s.innovations I] fun y => f.normTest.f (e.data x)
        ((e.draw x y).1,applyMatrix (e.M x) (e.draw x y).2) :=
      hi.mono fun _ he => congrArg (fun a : ℝ => ‖a‖) he
    rw [integral_congr_ae hn, Channel.Test.avg,← hp.map_eq,
      integral_map hp.measurable.aemeasurable (f.normTest.meas _).aestronglyMeasurable]

theorem total :
    (∫ x, ∫ y, H x y ∂s.innovations I ∂s.past I) =
      ∫ x, f.avg (e.data x) ∂s.past I :=
  integral_congr_ae (e.after.mono fun _ h => h.2.1)

include e in
theorem int_bound (hm : Measurable (Function.uncurry H))
    (hB : ∀ x, (∫ z, ‖f.f x z‖ ∂c.law x) ≤ B) :
    Integrable (Function.uncurry H) ((s.past I).prod (s.innovations I)) ∧
    (∫ z, ‖Function.uncurry H z‖ ∂(s.past I).prod (s.innovations I)) ≤ B := by
  have hb' : ∀ᵐ x ∂s.past I, (∫ y, ‖H x y‖ ∂s.innovations I) ≤ B := by
    filter_upwards [e.after] with x hx
    rw [hx.2.2]
    exact hB _
  have hi : Integrable (Function.uncurry H) ((s.past I).prod (s.innovations I)) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    refine ⟨e.after.mono fun _ h => h.1, Integrable.of_bound
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable B ?_⟩
    filter_upwards [hb'] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hx
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi.norm]
  simpa using integral_mono_ae hi.integral_norm_prod_left (integrable_const B) hb'

end Encoding

def raw (s : System l u) (F : s.Test m)
    (x : s.Past (Fin m)) (y : s.New (Fin m)) :=
  F (x.1,y.1) (fun i => (x.2 i,y.2 i))

theorem of_raw {F : s.Test m} (hm : Measurable (Function.uncurry F))
    (e : Encoding (s:=s) (s.raw F) f)
    (hB : ∀ x, (∫ z, ‖f.f x z‖ ∂c.law x) ≤ B) : s.Control F B := by
  have hp := s.join_law (Fin m)
  have h := e.int_bound (hm.comp hp.measurable) hB
  refine ⟨(hp.integrable_comp hm.aestronglyMeasurable).mp h.1,?_⟩
  rw [← hp.integral_comp']
  exact h.2

theorem fixed {F : s.Test m} (h : s.Control F B) (k : ℕ)
    (e : Encoding (s:=s) (s.block F k) f) :
    (s.row h).E (fun x => x^k) =
      ∫ x, f.avg (e.data x) ∂s.past (Fin m ⊕ Fin k) := by
  rw [condition h k,e.total]
end Projection.Replica.System
#print axioms Projection.Replica.System.Encoding.after
#print axioms Projection.Replica.System.of_raw
#print axioms Projection.Replica.System.fixed
