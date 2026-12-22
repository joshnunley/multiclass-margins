import Pursuit.Turned
/-! **One part of the energy does not involve the state.** If the marks and the common data split in
two independent parts, and one part of the energy does not involve the state, then the law of the
two branches and the two states is a product. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X X₁ X₂ P P₁ P₂ U : Type} [MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P] [MeasurableSpace P₁] [MeasurableSpace P₂] [MeasurableSpace U]
  {κ : Measure X} {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  {σ : Measure P} {σ₁ : Measure P₁} {σ₂ : Measure P₂} [IsProbabilityMeasure σ] [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {k : ℕ} {s : Fin k → ℝ}

/-- An energy with a part that does not involve the state. -/
def join (π₁ : X → X₁) (π₂ : X → X₂) (u₁ : P → P₁) (u₂ : P → P₂) (H₁ : P₁ × (Fin k → X₁) → U → ℝ) (h : P₂ × (Fin k → X₂) → ℝ) (z : P × (Fin k → X)) (v : U) : ℝ :=
  h (u₂ z.1, fun i => π₂ (z.2 i)) + H₁ (u₁ z.1, fun i => π₁ (z.2 i)) v

/-- The two parts of the common data and the marks. -/
def parts (π₁ : X → X₁) (π₂ : X → X₂) (u₁ : P → P₁) (u₂ : P → P₂) (q : (P × ((Fin k → X) × (Fin k → X))) × (U × U)) :
    ((P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U × U)) × (P₂ × ((Fin k → X₂) × (Fin k → X₂))) :=
  (((u₁ q.1.1, (fun i => π₁ (q.1.2.1 i), fun i => π₁ (q.1.2.2 i))), q.2), (u₂ q.1.1, (fun i => π₂ (q.1.2.1 i), fun i => π₂ (q.1.2.2 i))))

variable {π₁ : X → X₁} {π₂ : X → X₂} {u₁ : P → P₁} {u₂ : P → P₂} {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {a₁ : P₁ → ℝ} {a₂ : P₂ → ℝ}
  {H₁ : P₁ × (Fin k → X₁) → U → ℝ} {h : P₂ × (Fin k → X₂) → ℝ}

theorem pool_join (l : Load b₁ a₁ H₁) : pool ρ (join π₁ π₂ u₁ u₂ H₁ h) =
    fun z => both (fun q => pool ρ H₁ (u₁ q.1, q.2)) (fun q => h (u₂ q.1, q.2)) (z.1, fun i => (π₁ (z.2 i), π₂ (z.2 i))) := by
  funext z
  have e : ∫ v, Real.exp (join π₁ π₂ u₁ u₂ H₁ h z v) ∂ρ = Real.exp (h (u₂ z.1, fun i => π₂ (z.2 i))) * ∫ v, Real.exp (H₁ (u₁ z.1, fun i => π₁ (z.2 i)) v) ∂ρ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => Real.exp_add _ _)
  rw [pool, e, Real.log_mul (Real.exp_pos _).ne' (integral_exp_pos (l.int _)).ne', Real.log_exp, add_comm]
  rfl

/-- **The law of two branches and two states is a product.** -/
theorem pair_split (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving (fun x => (π₁ x, π₂ x)) κ (κ₁.prod κ₂))
    (hu : MeasurePreserving (fun p => (u₁ p, u₂ p)) σ (σ₁.prod σ₂)) (l : Load b₁ a₁ H₁) (t : Tame b₂ a₂ h) (m : Measurable (Function.uncurry (join π₁ π₂ u₁ u₂ H₁ h))) (d : ℕ) :
    MeasurePreserving (parts π₁ π₂ u₁ u₂) (pairLaw κ s ρ (join π₁ π₂ u₁ u₂ H₁ h) σ d) ((pairLaw κ₁ s ρ H₁ σ₁ d).prod (σ₂ ⊗ₘ lanes κ₂ k s h d)) := by
  have mu1 : Measurable u₁ := hu.measurable.fst
  have mu2 : Measurable u₂ := hu.measurable.snd
  have m1 : Measurable π₁ := hπ.measurable.fst
  have m2 : Measurable π₂ := hπ.measurable.snd
  have hb := hb₁.both hb₂
  have t1 := (l.tame (ρ := ρ)).par mu1
  have t2 := t.par mu2
  have tb := t1.both t2
  have K1 := (l.tame (ρ := ρ)).lanes hb₁ hs d
  have K2 := t.lanes hb₂ hs d
  have D1 := l.duo_markov (ρ := ρ)
  have tp : Tame (fun x => b₁ (π₁ x) + b₂ (π₂ x)) (fun p => a₁ (u₁ p) + a₂ (u₂ p)) (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) := by
    rw [pool_join l]; exact tb.comp hπ.measurable
  have hb' : Light κ fun x => b₁ (π₁ x) + b₂ (π₂ x) := hb.comp hπ
  have K := tp.lanes hb' hs d
  -- the marks
  have T0 : Measurable fun z : (Fin k → X) × (Fin k → X) => (((fun i => π₁ (z.1 i), fun i => π₁ (z.2 i)), (fun i => π₂ (z.1 i), fun i => π₂ (z.2 i))) :
      ((Fin k → X₁) × (Fin k → X₁)) × ((Fin k → X₂) × (Fin k → X₂))) :=
    (((all_meas m1).comp measurable_fst).prodMk ((all_meas m1).comp measurable_snd)).prodMk (((all_meas m2).comp measurable_fst).prodMk ((all_meas m2).comp measurable_snd))
  have L (p : P) : MeasurePreserving (fun z : (Fin k → X) × (Fin k → X) => (((fun i => π₁ (z.1 i), fun i => π₁ (z.2 i)), (fun i => π₂ (z.1 i), fun i => π₂ (z.2 i))) :
      ((Fin k → X₁) × (Fin k → X₁)) × ((Fin k → X₂) × (Fin k → X₂))))
      (lanes κ k s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) d p) ((lanes κ₁ k s (pool ρ H₁) d (u₁ p)).prod (lanes κ₂ k s h d (u₂ p))) := by
    have c := (lanes_both hb₁ hb₂ hs t1 t2 d p).comp (lanes_comp hb hπ hs tb d p)
    rw [lanes_par hb₁ hs (l.tame (ρ := ρ)) mu1, lanes_par hb₂ hs t mu2, ← pool_join l] at c
    exact c
  let K' : Kernel (P₁ × P₂) (((Fin k → X₁) × (Fin k → X₁)) × ((Fin k → X₂) × (Fin k → X₂))) :=
    ((lanes κ₁ k s (pool ρ H₁) d).comap Prod.fst measurable_fst) ×ₖ ((lanes κ₂ k s h d).comap Prod.snd measurable_snd)
  have eK' (q : P₁ × P₂) : K' q = (lanes κ₁ k s (pool ρ H₁) d q.1).prod (lanes κ₂ k s h d q.2) := by
    change (_ ×ₖ _) q = _
    rw [Kernel.prod_apply]; rfl
  have c1 := skew (K' := K') hu (fun p => by rw [eK']; exact L p) T0
  have c2 := skew_both (σ₁ := σ₁) (σ₂ := σ₂) (K := K') (T := id) measurable_id fun q => ⟨measurable_id, by rw [Measure.map_id]; exact eK' q⟩
  have c3 := c2.comp c1
  -- the states
  set M1 := σ₁ ⊗ₘ lanes κ₁ k s (pool ρ H₁) d with hM1
  set M2 := σ₂ ⊗ₘ lanes κ₂ k s h d with hM2
  let D' : Kernel ((P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (P₂ × ((Fin k → X₂) × (Fin k → X₂)))) (U × U) := (duo ρ H₁).comap Prod.fst measurable_fst
  have ed (q : P × ((Fin k → X) × (Fin k → X))) : duo ρ (join π₁ π₂ u₁ u₂ H₁ h) q = duo ρ H₁ (u₁ q.1, (fun i => π₁ (q.2.1 i), fun i => π₁ (q.2.2 i))) := by
    have p (z : P × (Fin k → X)) : post ρ (join π₁ π₂ u₁ u₂ H₁ h) z = post ρ H₁ (u₁ z.1, fun i => π₁ (z.2 i)) := by
      rw [post_apply m, post_apply l.meas]
      exact tilted_shift ρ _ _
    have pm : IsMarkovKernel (post ρ (join π₁ π₂ u₁ u₂ H₁ h)) := ⟨fun z => by rw [p]; exact (l.markov (ρ := ρ)).isProbabilityMeasure _⟩
    rw [l.duo_apply, duo, Kernel.prod_apply]
    change (post ρ (join π₁ π₂ u₁ u₂ H₁ h) (q.1, q.2.1)).prod (post ρ (join π₁ π₂ u₁ u₂ H₁ h) (q.1, q.2.2)) = _
    rw [p, p]
  have Dm : IsMarkovKernel (duo ρ (join π₁ π₂ u₁ u₂ H₁ h)) := ⟨fun q => by rw [ed]; exact D1.isProbabilityMeasure _⟩
  have c4 := skew (K := duo ρ (join π₁ π₂ u₁ u₂ H₁ h)) (K' := D') c3 (T := id) (fun q => ⟨measurable_id, by rw [Measure.map_id, ed]; rfl⟩) measurable_id
  have c5 := skew_both (σ₁ := M1) (σ₂ := M2) (K := D') (K₁ := duo ρ H₁) (K₂ := Kernel.const _ (Measure.dirac ())) (T := fun u : U × U => (u, ())) (measurable_id.prodMk measurable_const) fun q =>
    ⟨measurable_id.prodMk measurable_const, by
      rw [Kernel.const_apply]
      change Measure.map (fun u : U × U => (u, ())) (duo ρ H₁ q.1) = _
      rw [Measure.prod_dirac]⟩
  rw [Measure.compProd_const] at c5
  have c6 := (MeasurePreserving.id (M1 ⊗ₘ duo ρ H₁)).prod (measurePreserving_fst (μ := M2) (ν := Measure.dirac ()))
  exact c6.comp (c5.comp c4)

/-- **The mean of a product.** -/
theorem pair_product (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving (fun x => (π₁ x, π₂ x)) κ (κ₁.prod κ₂))
    (hu : MeasurePreserving (fun p => (u₁ p, u₂ p)) σ (σ₁.prod σ₂)) (l : Load b₁ a₁ H₁) (t : Tame b₂ a₂ h) (m : Measurable (Function.uncurry (join π₁ π₂ u₁ u₂ H₁ h))) (d : ℕ)
    {F : (P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U × U) → ℝ} (mF : Measurable F) {f : P₂ × ((Fin k → X₂) × (Fin k → X₂)) → ℝ} (mf : Measurable f) :
    ∫ q, F (parts π₁ π₂ u₁ u₂ q).1 * f (parts π₁ π₂ u₁ u₂ q).2 ∂pairLaw κ s ρ (join π₁ π₂ u₁ u₂ H₁ h) σ d =
      (∫ q, F q ∂pairLaw κ₁ s ρ H₁ σ₁ d) * ∫ q, f q ∂(σ₂ ⊗ₘ lanes κ₂ k s h d) := by
  have c := pair_split (ρ := ρ) hb₁ hb₂ hs hπ hu l t m d
  have mg : Measurable fun z : ((P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U × U)) × (P₂ × ((Fin k → X₂) × (Fin k → X₂))) => F z.1 * f z.2 := (mF.comp measurable_fst).mul (mf.comp measurable_snd)
  have e := integral_map (μ := pairLaw κ s ρ (join π₁ π₂ u₁ u₂ H₁ h) σ d) c.measurable.aemeasurable mg.aestronglyMeasurable
  rw [c.map_eq] at e
  have := (l.tame (ρ := ρ)).lanes hb₁ hs d
  have := t.lanes hb₂ hs d
  have := l.pair_prob (ρ := ρ) (σ := σ₁) hb₁ hs d
  exact e.symm.trans (integral_prod_mul F f)
end Projection.Gibbs
#print axioms Projection.Gibbs.pair_split
#print axioms Projection.Gibbs.pair_product
