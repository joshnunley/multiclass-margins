import Pursuit.RankKernel
/-! Supply every RawLevel field, including measurability of the
tilted kernel. Only the one diffuse process at s and the choice of
a transition kernel for the new mark are required. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Rank
variable {P X A B J V : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace V] {s t c : ℝ} {ν : Measure V} [IsProbabilityMeasure ν]
    {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}

theorem fiber (K : Kernel P X) [IsMarkovKernel K] (L : Kernel (P × X) A)
    [IsMarkovKernel L] (p : P) : (K ⊗ₖ L) p = K p ⊗ₘ atParent L p := by
  ext S h
  rw [Kernel.compProd_apply h,Measure.compProd_apply h]
  rfl

variable (g : Grown ν c d w f) (hs : 0 < s) (K : Kernel P X) [IsMarkovKernel K]

include hs g in
theorem posterior : ∃ L : Kernel P X, IsMarkovKernel L ∧
    ∀ p, L p = law s (K p) (fun x => d.energy (p,x)) := by
  let D := fun p x => ENNReal.ofReal (Real.exp (s *
    (d.energy (p,x) - recursion s K d.energy p)))
  have m : Measurable (Function.uncurry D) :=
    ((d.me.sub ((recursion_meas s K d.me).comp measurable_fst)).const_mul _).exp.ennreal_ofReal
  have e (p) : K.withDensity D p = law s (K p) (fun x => d.energy (p,x)) :=
    Kernel.withDensity_apply K m p
  refine ⟨K.withDensity D,⟨fun p => ?_⟩,e⟩
  rw [e]
  exact (bounded_step (K p) hs (d.me.comp measurable_prodMk_left)
    (fun x => g.valid.energy (p,x))).1.probability

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
    [Nonempty A] [Nonempty B] [Nonempty X] (src : Source s) (ht : s < t)

include g hs ht src in
theorem raw : ∃ h : RawLevel d s, h.mark = K := by
  obtain ⟨L,hl,e⟩ := posterior g hs K
  obtain ⟨first,hf,p⟩ := src.clouds (K ⊗ₖ d.original)
  obtain ⟨last,hp,q⟩ := src.clouds (L ⊗ₖ d.tilted)
  obtain ⟨r,hr,k⟩ := src.bare d.bare
  refine ⟨⟨hs,ht,K,first,last,r,?_,?_,k⟩,rfl⟩
  · intro x
    rw [← fiber]
    exact p x
  intro x
  rw [← e,← fiber]
  exact q x

include g hs ht src in
theorem construct [Countable J] :
    ∃ h : RawLevel d s, h.mark = K ∧
      Grown ν c (build (h.level g) (Classical.choice sorter_exists)) (paths w) (scores f) := by
  obtain ⟨h,e⟩ := raw g hs K src ht
  exact ⟨h,e,g.prepend h⟩

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.posterior
#print axioms Projection.Cascade.Rank.raw
#print axioms Projection.Cascade.Rank.construct
