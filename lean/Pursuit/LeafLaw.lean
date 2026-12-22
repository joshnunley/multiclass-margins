import Pursuit.LeafFlatten
/-! Verification for every finite nesting of the admissible constructors.
The only point-process data in a new level are the raw marked point laws. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P V A B X J : Type} [MeasurableSpace P] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {c s t : ℝ} {ν : Measure V} [IsProbabilityMeasure ν]

namespace Grown
variable {d : Family P A B t} {w : J → B → ℝ} {f : J → (P × A) × V → ℝ}
    (g : Grown ν c d w f)
include g

theorem valid : Valid ν c d w f := by
  induction g with
  | tip r => exact valid_tip ν r
  | node _ h D ih => exact ih.node h D

theorem integrable (σ : Measure P) [IsProbabilityMeasure σ] : Integrable d.energy σ :=
  Integrable.of_bound d.me.aestronglyMeasurable c
    (Eventually.of_forall fun p => by simpa using g.valid.energy p)

theorem old [Countable J] (σ : Measure P) [IsProbabilityMeasure σ] :
    ∀ᵐ z ∂σ ⊗ₘ d.original, (∑' i, w i (d.forget z.2) * leafValue ν f i z) = d.weighted z.1 z.2 :=
  Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (Measurable.tsum fun i =>
      ((g.valid.m i).comp (d.measurable.comp measurable_snd)).mul
        (leafValue_meas (g.valid.mf i))) d.mw)
    (Eventually.of_forall g.valid.old)
end Grown

structure RawLevel (d : Family (P × X) A B t) (s : ℝ) where
  pos : 0 < s
  lt : s < t
  mark : Kernel P X
  [probMark : IsMarkovKernel mark]
  first : Kernel P (Cloud (X × A))
  last : Kernel P (Cloud (X × A))
  weights : Measure (Cloud B)
  [probFirst : IsMarkovKernel first]
  [probLast : IsMarkovKernel last]
  [prob : IsProbabilityMeasure weights]
  prior : ∀ p, Process s (mark p ⊗ₘ atParent d.original p) (first p)
  post : ∀ p, Process s (law s (mark p) (fun x => d.energy (p,x)) ⊗ₘ
    atParent d.tilted p) (last p)
  unmarked : Process s d.bare weights

attribute [instance] RawLevel.probMark RawLevel.probFirst RawLevel.probLast RawLevel.prob
variable {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}

def RawLevel.level (h : RawLevel d s) (g : Grown ν c d w f) : Level d s where
  pos := h.pos
  lt := h.lt
  mark := h.mark
  fin := fun p => (bounded_step (h.mark p) h.pos (d.me.comp measurable_prodMk_left)
      (fun x => g.valid.energy (p,x))).1
  first := h.first
  last := h.last
  weights := h.weights
  prior := h.prior
  post := h.post
  unmarked := h.unmarked

theorem Grown.prepend [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
    [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
    (g : Grown ν c d w f) (h : RawLevel d s) :
    Grown ν c (build (h.level g) (Classical.choice sorter_exists)) (paths w) (scores f) :=
  g.node _ _

end Projection.Cascade
#print axioms Projection.Cascade.Grown.valid
#print axioms Projection.Cascade.Grown.integrable
#print axioms Projection.Cascade.Grown.old
#print axioms Projection.Cascade.Grown.prepend
