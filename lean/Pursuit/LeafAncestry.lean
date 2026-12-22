import Pursuit.LeafPermutation
/-! For every finite tree and every history readout, a single
permutation preserves the entire matrix of common branch depths. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P A X B J V T : Type} [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace V] {s t c : ℝ} {ν : Measure V}

theorem Agrees.node [StandardBorelSpace A] [StandardBorelSpace X] [StandardBorelSpace B]
    [Nonempty A] [Nonempty X] [Nonempty B] {d : Family (P × X) A B t}
    {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ} {ℓ : J → J → ℕ}
    {R : J → ((P × X) × A) × V → T}
    (a : Agrees ν d w f ℓ R) (h : Level d s) (D : Sorter (X × A)) :
    Agrees ν (build h D) (paths w) (scores f) (depth ℓ) (branchRead R) := by
  obtain ⟨E,hm,ha,he⟩ := a
  let d' := build h D
  let S := {z : P × Cloud (X × A) | Matches (altered h z) (d'.relabel z.1 z.2)}
  let C := {z : P × Cloud (X × A) | ∀ i, descend z i ∈ E}
  have mS : MeasurableSet S := matches_meas (altered_meas h)
    (fun i => (measurable_pi_apply i).comp d'.mr)
  have mC : MeasurableSet C := by
    simp only [C,ofPred_forall]
    exact MeasurableSet.iInter fun i => (descend_meas i) hm
  refine ⟨S ∩ C,mS.inter mC,fun p => ?_,fun z hz => ?_⟩
  · have mE : MeasurableSet {y : X × A | ((p,y.1),y.2) ∈ E} :=
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd) hm
    have hE := all_marks h.pos (h.prior p).ppp mE (Measure.ae_compProd_of_ae_ae mE
      (Eventually.of_forall fun x => ha (p,x)))
    exact ((renew h D p).2.matches.and hE)
  · obtain ⟨e,hei⟩ := Matches.equiv hz.1
    choose g hg using fun i => he (descend z i) (hz.2 i)
    exact ⟨join e g,Aligned.joined h D hei hg⟩

theorem Agrees.joint {d : Family P A B t} {w : J → B → ℝ} {f : J → (P × A) × V → ℝ}
    {ℓ : J → J → ℕ} {R : J → (P × A) × V → T}
    (a : Agrees ν d w f ℓ R) (μ : Measure P) [IsProbabilityMeasure μ] :
    ∀ᵐ z ∂μ ⊗ₘ d.original, ∃ π, Aligned ν d w f ℓ R z π := by
  obtain ⟨E,hm,ha,he⟩ := a
  exact (Measure.ae_compProd_of_ae_ae hm (Eventually.of_forall ha)).mono he

theorem Grown.ancestry [IsProbabilityMeasure ν]
    {d : Family P A B t} {w : J → B → ℝ} {f : J → (P × A) × V → ℝ}
    (g : Grown ν c d w f) : ∃ ℓ, Agrees ν d w f ℓ f := by
  induction g with
  | tip r => exact ⟨_,agrees_tip ν r r.h⟩
  | node _ h D ih =>
    obtain ⟨ℓ,a⟩ := ih
    exact ⟨depth ℓ,a.node h D⟩

end Projection.Cascade
#print axioms Projection.Cascade.Agrees.node
#print axioms Projection.Cascade.Agrees.joint
#print axioms Projection.Cascade.Grown.ancestry
