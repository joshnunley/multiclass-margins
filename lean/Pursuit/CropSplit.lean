import Pursuit.TurnedAll
/-! **One part of the energy does not involve the state, for several draws.** The mean of a function of
the states of all draws, times a function of the second part of the marks at two of them, is a product. -/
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
  {π₁ : X → X₁} {π₂ : X → X₂} {u₁ : P → P₁} {u₂ : P → P₂} {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {a₁ : P₁ → ℝ} {a₂ : P₂ → ℝ}
  {H₁ : P₁ × (Fin k → X₁) → U → ℝ} {h : P₂ × (Fin k → X₂) → ℝ}

/-- The two parts of the common data and of the marks along several branches. -/
def halves (π₁ : X → X₁) (π₂ : X → X₂) (u₁ : P → P₁) (u₂ : P → P₂) {n : ℕ} (q : P × (Fin n → Fin k → X)) : (P₁ × (Fin n → Fin k → X₁)) × (P₂ × (Fin n → Fin k → X₂)) :=
  ((u₁ q.1, fun i l => π₁ (q.2 i l)), (u₂ q.1, fun i l => π₂ (q.2 i l)))

theorem rows_meas {n : ℕ} {π : X → X₁} (hπ : Measurable π) : Measurable fun (m : Fin n → Fin k → X) i l => π (m i l) :=
  measurable_pi_lambda _ fun i => (all_meas hπ).comp (measurable_pi_apply i)

/-- **The marks of the two parts are independent.** -/
theorem boughs_split (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving (fun x => (π₁ x, π₂ x)) κ (κ₁.prod κ₂))
    (hu : MeasurePreserving (fun p => (u₁ p, u₂ p)) σ (σ₁.prod σ₂)) (l : Load b₁ a₁ H₁) (t : Tame b₂ a₂ h) {n : ℕ} (e : Fin n → Fin k → ℕ) :
    MeasurePreserving (halves π₁ π₂ u₁ u₂) (boughs κ s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) σ e) ((boughs κ₁ s (pool ρ H₁) σ₁ e).prod (boughs κ₂ s h σ₂ e)) := by
  have mu1 : Measurable u₁ := hu.measurable.fst
  have mu2 : Measurable u₂ := hu.measurable.snd
  have m1 : Measurable π₁ := hπ.measurable.fst
  have m2 : Measurable π₂ := hπ.measurable.snd
  have hb := hb₁.both hb₂
  have t1 := (l.tame (ρ := ρ)).par mu1
  have t2 := t.par mu2
  have tb := t1.both t2
  have K1 := (l.tame (ρ := ρ)).grove hb₁ hs
  have K2 := t.grove hb₂ hs
  have tp : Tame (fun x => b₁ (π₁ x) + b₂ (π₂ x)) (fun p => a₁ (u₁ p) + a₂ (u₂ p)) (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) := by
    rw [pool_join l]; exact tb.comp hπ.measurable
  have hb' : Light κ fun x => b₁ (π₁ x) + b₂ (π₂ x) := hb.comp hπ
  have K := tp.grove hb' hs
  have K1' : IsMarkovKernel ((grove κ₁ k s (pool ρ H₁)).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  have K2' : IsMarkovKernel ((grove κ₂ k s h).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  have K' : IsMarkovKernel ((grove κ k s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h))).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  have T0 : Measurable fun m : Fin n → Fin k → X => ((fun i l => π₁ (m i l), fun i l => π₂ (m i l)) : (Fin n → Fin k → X₁) × (Fin n → Fin k → X₂)) := (rows_meas m1).prodMk (rows_meas m2)
  have L (p : P) : MeasurePreserving (fun m : Fin n → Fin k → X => ((fun i l => π₁ (m i l), fun i l => π₂ (m i l)) : (Fin n → Fin k → X₁) × (Fin n → Fin k → X₂)))
      ((grove κ k s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h))).map (pick e) p) (((grove κ₁ k s (pool ρ H₁)).map (pick e) (u₁ p)).prod ((grove κ₂ k s h).map (pick e) (u₂ p))) := by
    have c := (grove_both hb₁ hb₂ hs t1 t2 p).comp (grove_comp hb hπ hs tb p)
    rw [grove_par hb₁ hs (l.tame (ρ := ρ)) mu1, grove_par hb₂ hs t mu2, ← pool_join l] at c
    have g1 : MeasurePreserving (pick (X := X₁) e) (grove κ₁ k s (pool ρ H₁) (u₁ p)) ((grove κ₁ k s (pool ρ H₁)).map (pick e) (u₁ p)) := ⟨pick_meas _, (Kernel.map_apply _ (pick_meas _) _).symm⟩
    have g2 : MeasurePreserving (pick (X := X₂) e) (grove κ₂ k s h (u₂ p)) ((grove κ₂ k s h).map (pick e) (u₂ p)) := ⟨pick_meas _, (Kernel.map_apply _ (pick_meas _) _).symm⟩
    have g : MeasurePreserving (pick (X := X) e) (grove κ k s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) p) ((grove κ k s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h))).map (pick e) p) :=
      ⟨pick_meas _, (Kernel.map_apply _ (pick_meas _) _).symm⟩
    exact through g (g1.prod g2) c T0 fun _ => rfl
  let Q : Kernel (P₁ × P₂) ((Fin n → Fin k → X₁) × (Fin n → Fin k → X₂)) :=
    (((grove κ₁ k s (pool ρ H₁)).map (pick e)).comap Prod.fst measurable_fst) ×ₖ (((grove κ₂ k s h).map (pick e)).comap Prod.snd measurable_snd)
  have eQ (q : P₁ × P₂) : Q q = ((grove κ₁ k s (pool ρ H₁)).map (pick e) q.1).prod ((grove κ₂ k s h).map (pick e) q.2) := by
    change (_ ×ₖ _) q = _
    rw [Kernel.prod_apply]; rfl
  have c1 := skew (K' := Q) hu (fun p => by rw [eQ]; exact L p) T0
  have c2 := skew_both (σ₁ := σ₁) (σ₂ := σ₂) (K := Q) (T := id) measurable_id fun q => ⟨measurable_id, by rw [Measure.map_id]; exact eQ q⟩
  exact c2.comp c1

/-- **The mean of a product.** -/
theorem crop_product (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving (fun x => (π₁ x, π₂ x)) κ (κ₁.prod κ₂))
    (hu : MeasurePreserving (fun p => (u₁ p, u₂ p)) σ (σ₁.prod σ₂)) (l : Load b₁ a₁ H₁) (t : Tame b₂ a₂ h) (m : Measurable (Function.uncurry (join π₁ π₂ u₁ u₂ H₁ h))) {n : ℕ} (e : Fin n → Fin k → ℕ)
    {F : (P₁ × (Fin n → Fin k → X₁)) × (Fin n → U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) {f : P₂ × (Fin n → Fin k → X₂) → ℝ} (mf : Measurable f) :
    crop κ s ρ (join π₁ π₂ u₁ u₂ H₁ h) σ e (fun q => F ((halves π₁ π₂ u₁ u₂ q.1).1, q.2) * f (halves π₁ π₂ u₁ u₂ q.1).2) = crop κ₁ s ρ H₁ σ₁ e F * ∫ q, f q ∂boughs κ₂ s h σ₂ e := by
  have c := boughs_split (ρ := ρ) hb₁ hb₂ hs hπ hu l t e
  have K1 := (l.tame (ρ := ρ)).grove hb₁ hs
  have K2 := t.grove hb₂ hs
  have K1' : IsMarkovKernel ((grove κ₁ k s (pool ρ H₁)).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  have K2' : IsMarkovKernel ((grove κ₂ k s h).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  let Fb : P₁ × (Fin n → Fin k → X₁) → ℝ := fun q => ∫ u, F (q, u) ∂(Measure.pi fun i => post ρ H₁ (q.1, q.2 i))
  have mFb : Measurable Fb := (l.inner mF hF).1
  have mg : Measurable fun z : (P₁ × (Fin n → Fin k → X₁)) × (P₂ × (Fin n → Fin k → X₂)) => Fb z.1 * f z.2 := (mFb.comp measurable_fst).mul (mf.comp measurable_snd)
  have x := integral_map (μ := boughs κ s (pool ρ (join π₁ π₂ u₁ u₂ H₁ h)) σ e) c.measurable.aemeasurable mg.aestronglyMeasurable
  rw [c.map_eq] at x
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun q => ?_)) (x.symm.trans (integral_prod_mul Fb f))
  have p (z : P × (Fin k → X)) : post ρ (join π₁ π₂ u₁ u₂ H₁ h) z = post ρ H₁ (u₁ z.1, fun i => π₁ (z.2 i)) := by
    rw [post_apply m, post_apply l.meas]
    exact tilted_shift ρ _ _
  simp only [p]
  rw [integral_mul_const]
  rfl

/-- The marks of one part along two of the leaves of a tree. -/
theorem Bush.two_in (c : Bush κ k s) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving π₂ κ κ₂) (t : Tame b₂ a₂ h) {n : ℕ} (j : Fin n → c.J) (l l' : Fin n)
    {f : P₂ × ((Fin k → X₂) × (Fin k → X₂)) → ℝ} (mf : Measurable f) :
    ∫ q, f (q.1, (q.2 l, q.2 l')) ∂boughs κ₂ s h σ₂ (fun i => c.path (j i)) = ∫ q, f q ∂(σ₂ ⊗ₘ lanes κ₂ k s h (c.dist (j l) (j l'))) := by
  have K2 := t.grove hb₂ hs
  have K2' : IsMarkovKernel ((grove κ₂ k s h).map (pick fun i => c.path (j i))) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  have K3 := t.lanes hb₂ hs (c.dist (j l) (j l'))
  have mt : Measurable fun m : Fin n → Fin k → X₂ => (m l, m l') := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have w (p : P₂) : MeasurePreserving (fun m : Fin n → Fin k → X₂ => (m l, m l')) ((grove κ₂ k s h).map (pick fun i => c.path (j i)) p) (lanes κ₂ k s h (c.dist (j l) (j l')) p) := by
    have q := c.two_of (hb₂.comp hπ) hs (t.comp hπ.measurable) (j l) (j l') p
    have mS : Measurable fun m : (Fin k → ℕ) → Fin k → X₂ => (m (c.path (j l)), m (c.path (j l'))) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    have r := through (grove_comp hb₂ hπ hs t p) (lanes_comp hb₂ hπ hs t (c.dist (j l) (j l')) p) q mS fun _ => rfl
    refine ⟨mt, ?_⟩
    rw [Kernel.map_apply _ (pick_meas _), Measure.map_map mt (pick_meas _), ← r.map_eq]
    rfl
  have sk := skew (MeasurePreserving.id σ₂) w mt
  have x := integral_map (μ := boughs κ₂ s h σ₂ fun i => c.path (j i)) sk.measurable.aemeasurable mf.aestronglyMeasurable
  rw [sk.map_eq] at x
  exact x.symm
end Projection.Gibbs
#print axioms Projection.Gibbs.boughs_split
#print axioms Projection.Gibbs.crop_product
#print axioms Projection.Gibbs.Bush.two_in
