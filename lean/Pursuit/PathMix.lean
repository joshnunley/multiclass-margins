import Pursuit.ColorBridge
/-! If a bare component has one fixed conditional law and is independent
of an observable at every history, averaging the history keeps the
product, even when the law of the observable varies. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Path
variable {X A B T : Type} [MeasurableSpace X] [MeasurableSpace A]
  [MeasurableSpace B] [MeasurableSpace T] {σ : Measure X} [IsProbabilityMeasure σ]
  {K : Kernel X A} [IsMarkovKernel K] {β : Measure B} [IsProbabilityMeasure β]
  {F : A → B} {G : X × A → T}

theorem mix (mf : Measurable F) (mg : Measurable G)
    (e : ∀ x, MeasurePreserving (fun a => (F a,G (x,a))) (K x)
      (β.prod ((K x).map (fun a => G (x,a))))) :
    MeasurePreserving (fun a => (F a.2,G a)) (σ ⊗ₘ K) (β.prod ((σ ⊗ₘ K).map G)) := by
  have m : Measurable (fun a : X × A => (F a.2,G a)) := (mf.comp (measurable_snd : Measurable (Prod.snd : X × A → A))).prodMk mg
  refine ⟨m,(Measure.prod_eq ?_).symm⟩
  intro S U hs hu
  rw [Measure.map_apply m (hs.prod hu),Measure.map_apply mg hu,
    Measure.compProd_apply (m (hs.prod hu)),Measure.compProd_apply (mg hu),
    ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left (mg hu))]
  apply lintegral_congr
  intro x
  have h := congrArg (fun ν : Measure (B × T) => ν (S ×ˢ U)) (e x).map_eq
  erw [Measure.map_apply (e x).measurable (hs.prod hu), Measure.prod_prod,
    Measure.map_apply (mg.comp measurable_prodMk_left) hu] at h
  exact h

theorem two {μ : Measure T} [IsProbabilityMeasure μ] {i j : ℕ} (h : i ≠ j) :
    MeasurePreserving (fun z : ℕ → T => (z i,z j)) (Rank.seq μ) (μ.prod μ) := by
  have p := (iIndepFun_infinitePi (P:=fun _ : ℕ => μ) (X:=fun _ => id)
    (fun _ => measurable_id)).indepFun h
  refine ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),?_⟩
  rw [p.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable,Measure.infinitePi_map_eval,Measure.infinitePi_map_eval]

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.mix
#print axioms Projection.Cascade.Path.two
