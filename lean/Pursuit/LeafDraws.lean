import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Measure.Tilted
import Pursuit.PathMix
/-! **Labels and states.** Draws of a label from a countable set and of a state whose law depends on the
label. The labels can be drawn first, and then the states independently. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {J U : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] [MeasurableSpace U]

/-- Independent states at given labels. -/
def states (κ : Kernel J U) (n : ℕ) : Kernel (Fin n → J) (Fin n → U) := Kernel.ofFunOfCountable fun j => Measure.pi fun l => κ (j l)

theorem states_apply (κ : Kernel J U) {n : ℕ} (j : Fin n → J) : states κ n j = Measure.pi fun l => κ (j l) := rfl

instance states_markov (κ : Kernel J U) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (states κ n) := ⟨fun j => by rw [states_apply]; infer_instance⟩

/-- **The labels first, then the states.** -/
theorem pi_split {m : Measure J} [IsProbabilityMeasure m] (κ : Kernel J U) [IsMarkovKernel κ] (n : ℕ) :
    MeasurePreserving (fun q : (Fin n → J) × (Fin n → U) => fun l => (q.1 l, q.2 l)) ((Measure.pi fun _ : Fin n => m) ⊗ₘ states κ n) (Measure.pi fun _ : Fin n => m ⊗ₘ κ) := by
  have mz : Measurable fun q : (Fin n → J) × (Fin n → U) => fun l => (q.1 l, q.2 l) :=
    measurable_pi_lambda _ fun l => ((measurable_pi_apply l).comp measurable_fst).prodMk ((measurable_pi_apply l).comp measurable_snd)
  refine ⟨mz, (Measure.pi_eq fun t ht => ?_).symm⟩
  have mt := MeasurableSet.univ_pi ht
  rw [Measure.map_apply mz mt, Measure.compProd_apply (mz mt)]
  have e (j : Fin n → J) : states κ n j (Prod.mk j ⁻¹' ((fun q : (Fin n → J) × (Fin n → U) => fun l => (q.1 l, q.2 l)) ⁻¹' univ.pi t)) = ∏ l, κ (j l) (Prod.mk (j l) ⁻¹' t l) := by
    rw [states_apply, ← Measure.pi_pi]
    congr 1
  have mk (l : Fin n) : Measurable fun j => κ j (Prod.mk j ⁻¹' t l) := Kernel.measurable_kernel_prodMk_left (ht l)
  have ind := iIndepFun_pi (μ := fun _ : Fin n => m) (X := fun l j => κ j (Prod.mk j ⁻¹' t l)) fun l => (mk l).aemeasurable
  have mk' (l : Fin n) : Measurable fun j : Fin n → J => κ (j l) (Prod.mk (j l) ⁻¹' t l) := (mk l).comp (measurable_pi_apply l)
  have q := lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ ind mk'
  rw [lintegral_congr e, q]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Measure.compProd_apply (ht l)]
  exact (measurePreserving_eval (fun _ : Fin n => m) l).lintegral_comp (mk l)

omit [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] in
/-- Two coordinates of independent draws. -/
theorem two_at {n : ℕ} {μ : Fin n → Measure U} [∀ i, IsProbabilityMeasure (μ i)] {a b : Fin n} (h : a ≠ b) :
    MeasurePreserving (fun u : Fin n → U => (u a, u b)) (Measure.pi μ) ((μ a).prod (μ b)) := by
  have p := (iIndepFun_pi (μ := μ) (X := fun _ => id) fun _ => aemeasurable_id).indepFun h
  refine ⟨(measurable_pi_apply a).prodMk (measurable_pi_apply b), ?_⟩
  have q := p.map_prod_eq_prod_map_map (measurable_pi_apply a).aemeasurable (measurable_pi_apply b).aemeasurable
  have ea := (measurePreserving_eval μ a).map_eq
  have eb := (measurePreserving_eval μ b).map_eq
  refine q.trans ?_
  exact congrArg₂ Measure.prod ea eb

omit [MeasurableSingletonClass J] [Countable J] in
/-- The state at a label drawn from a reweighted law. -/
theorem tilt_split {ρ : Measure U} [IsProbabilityMeasure ρ] {E : J × U → ℝ} (mE : Measurable E) (one : ∀ j, Integrable (fun u => Real.exp (E (j, u))) ρ)
    {K : Kernel J U} (hK : ∀ j, K j = ρ.tilted fun u => E (j, u)) :
    ((Measure.count : Measure J).prod ρ).tilted E = (((Measure.count : Measure J).prod ρ).tilted E).map Prod.fst ⊗ₘ K := by
  set G := (Measure.count : Measure J).prod ρ with hG
  set Z := ∫ z, Real.exp (E z) ∂G with hZ
  have mk : IsMarkovKernel K := ⟨fun j => by rw [hK]; exact isProbabilityMeasure_tilted (one j)⟩
  have mD : Measurable fun z : J × U => ENNReal.ofReal (Real.exp (E z) / Z) := (mE.exp.div_const _).ennreal_ofReal
  have zp : IsZeroOrProbabilityMeasure (G.tilted E) := inferInstance
  have fin : IsFiniteMeasure ((G.tilted E).map Prod.fst) := inferInstance
  refine Measure.ext fun S hS => ?_
  have mS : Measurable fun j => K j (Prod.mk j ⁻¹' S) := Kernel.measurable_kernel_prodMk_left hS
  have mS' : Measurable fun z : J × U => K z.1 (Prod.mk z.1 ⁻¹' S) := mS.comp measurable_fst
  rw [Measure.compProd_apply hS, lintegral_map mS measurable_fst]
  change G.withDensity (fun z => ENNReal.ofReal (Real.exp (E z) / Z)) S = ∫⁻ z, K z.1 (Prod.mk z.1 ⁻¹' S) ∂G.withDensity fun z => ENNReal.ofReal (Real.exp (E z) / Z)
  rw [lintegral_withDensity_eq_lintegral_mul _ mD mS', withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_prod _ (mD.indicator hS).aemeasurable, lintegral_prod _ (mD.mul mS').aemeasurable]
  refine lintegral_congr fun j => ?_
  have hj : MeasurableSet (Prod.mk j ⁻¹' S) := measurable_prodMk_left hS
  have mj : Measurable fun u => ENNReal.ofReal (Real.exp (E (j, u)) / Z) := mD.comp measurable_prodMk_left
  have Zj : 0 < ∫ u, Real.exp (E (j, u)) ∂ρ := integral_exp_pos (one j)
  have l : ∫⁻ u, S.indicator (fun z => ENNReal.ofReal (Real.exp (E z) / Z)) (j, u) ∂ρ = ∫⁻ u in Prod.mk j ⁻¹' S, ENNReal.ofReal (Real.exp (E (j, u)) / Z) ∂ρ :=
    Eq.trans (lintegral_congr fun u => rfl) (lintegral_indicator hj _)
  have r : ∫⁻ u, ENNReal.ofReal (Real.exp (E (j, u)) / Z) * K j (Prod.mk j ⁻¹' S) ∂ρ = (∫⁻ u, ENNReal.ofReal (Real.exp (E (j, u)) / Z) ∂ρ) * K j (Prod.mk j ⁻¹' S) := lintegral_mul_const _ mj
  have t : ∫⁻ u, ENNReal.ofReal (Real.exp (E (j, u)) / Z) ∂ρ = ENNReal.ofReal ((∫ u, Real.exp (E (j, u)) ∂ρ) / Z) := by
    rw [← integral_div, ofReal_integral_eq_lintegral_ofReal ((one j).div_const _) (Eventually.of_forall fun u => div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]
  refine l.trans (Eq.trans ?_ r.symm)
  have mj' : Measurable fun u => ENNReal.ofReal (Real.exp (E (j, u)) / ∫ v, Real.exp (E (j, v)) ∂ρ) := ((mE.comp measurable_prodMk_left).exp.div_const _).ennreal_ofReal
  rw [t, hK, tilted_apply' _ _ hj, ← lintegral_const_mul _ mj']
  refine lintegral_congr fun u => ?_
  rw [← ENNReal.ofReal_mul (div_nonneg Zj.le (integral_nonneg fun _ => (Real.exp_pos _).le))]
  congr 1
  have c := mul_inv_cancel₀ Zj.ne'
  simp only [div_eq_mul_inv]
  linear_combination (-(Real.exp (E (j, u)) * Z⁻¹)) * c

/-- **An average with two of the states.** The other states are not used. -/
theorem pair_draw {m : Measure J} [IsProbabilityMeasure m] (κ : Kernel J U) [IsMarkovKernel κ] {n : ℕ} {l l' : Fin n} (h : l ≠ l')
    {G : (Fin n → J) → ℝ} {A : ℝ} (hG : ∀ j, |G j| ≤ A) {F : (J × J) × (U × U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) :
    ∫ z, G (fun i => (z i).1) * F (((z l).1, (z l').1), ((z l).2, (z l').2)) ∂(Measure.pi fun _ : Fin n => m ⊗ₘ κ) =
      ∫ j, G j * ∫ u, F ((j l, j l'), u) ∂(κ (j l)).prod (κ (j l')) ∂(Measure.pi fun _ : Fin n => m) := by
  have mG : Measurable G := measurable_of_countable _
  have m1 : Measurable fun z : Fin n → J × U => G (fun i => (z i).1) := mG.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)
  have m2 : Measurable fun z : Fin n → J × U => F (((z l).1, (z l').1), ((z l).2, (z l').2)) :=
    mF.comp (((measurable_pi_apply l).fst.prodMk (measurable_pi_apply l').fst).prodMk ((measurable_pi_apply l).snd.prodMk (measurable_pi_apply l').snd))
  have mt : Measurable fun z : Fin n → J × U => G (fun i => (z i).1) * F (((z l).1, (z l').1), ((z l).2, (z l').2)) := m1.mul m2
  have p := pi_split (m := m) κ n
  have mt' : Measurable fun q : (Fin n → J) × (Fin n → U) => G q.1 * F ((q.1 l, q.1 l'), (q.2 l, q.2 l')) := mt.comp p.measurable
  have i : Integrable (fun q : (Fin n → J) × (Fin n → U) => G q.1 * F ((q.1 l, q.1 l'), (q.2 l, q.2 l'))) ((Measure.pi fun _ : Fin n => m) ⊗ₘ states κ n) :=
    Integrable.of_bound mt'.aestronglyMeasurable (A * B) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hG _) (hF _) (abs_nonneg _) ((abs_nonneg _).trans (hG q.1)))
  rw [← p.map_eq, integral_map p.measurable.aemeasurable mt.aestronglyMeasurable, Measure.integral_compProd i]
  refine integral_congr_ae (Eventually.of_forall fun j => ?_)
  simp only
  rw [integral_const_mul, states_apply]
  congr 1
  have t := two_at (μ := fun i => κ (j i)) h
  have mj : Measurable fun u : U × U => F ((j l, j l'), u) := mF.comp measurable_prodMk_left
  have q := integral_map (μ := Measure.pi fun i => κ (j i)) t.measurable.aemeasurable (f := fun u : U × U => F ((j l, j l'), u)) mj.aestronglyMeasurable
  rw [t.map_eq] at q
  exact q.symm

/-- Draws of labels that are renamed. -/
theorem perm_draw {m : Measure J} [IsProbabilityMeasure m] (π : J → J) {n : ℕ} (g : (Fin n → J) → ℝ) :
    ∫ j, g j ∂(Measure.pi fun _ : Fin n => m.map π) = ∫ j, g (fun i => π (j i)) ∂(Measure.pi fun _ : Fin n => m) := by
  have mπ : Measurable π := measurable_of_countable _
  have pm : IsProbabilityMeasure (m.map π) := Measure.isProbabilityMeasure_map mπ.aemeasurable
  have e := Measure.pi_map_pi (μ := fun _ : Fin n => m) (f := fun _ => π) fun _ => mπ.aemeasurable
  rw [← e, integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]

/-- Integrals over labels with random weights. -/
theorem label_sum {Ω I : Type} [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → Measure I} (hD : ∀ᵐ ω ∂P, IsProbabilityMeasure (D ω)) (mD : ∀ j, Measurable fun ω => D ω {j}) {f : I → Ω → ℝ} (mf : ∀ j, Measurable (f j)) {B : ℝ}
    (hf : ∀ j ω, |f j ω| ≤ B) :
    ∫ ω, ∫ j, f j ω ∂D ω ∂P = ∑' j, ∫ ω, (D ω).real {j} * f j ω ∂P := by
  have a : ∀ᵐ ω ∂P, ∫ j, f j ω ∂D ω = ∑' j, (D ω).real {j} * f j ω := hD.mono fun ω h => by
    have i : Integrable (fun j => f j ω) (D ω) := Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable B (Eventually.of_forall fun j => hf j ω)
    rw [integral_countable i]
    exact tsum_congr fun j => rfl
  have mr (j : I) : Measurable fun ω => (D ω).real {j} * f j ω := (mD j).ennreal_toReal.mul (mf j)
  rw [integral_congr_ae a, integral_tsum fun j => (mr j).aestronglyMeasurable]
  have B0 (j : I) (ω : Ω) : 0 ≤ B := (abs_nonneg _).trans (hf j ω)
  have b (j : I) (ω : Ω) (h : IsProbabilityMeasure (D ω)) : ‖(D ω).real {j} * f j ω‖ₑ ≤ D ω {j} * ENNReal.ofReal B := by
    rw [enorm_mul]
    refine mul_le_mul' ?_ ?_
    · rw [measureReal_def, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · rw [← ofReal_norm, Real.norm_eq_abs]; exact ENNReal.ofReal_le_ofReal (hf j ω)
  have c : ∑' j, ∫⁻ ω, ‖(D ω).real {j} * f j ω‖ₑ ∂P ≤ ENNReal.ofReal B := by
    calc _ ≤ ∑' j, ∫⁻ ω, D ω {j} * ENNReal.ofReal B ∂P := ENNReal.tsum_le_tsum fun j => lintegral_mono_ae (hD.mono fun ω h => b j ω h)
      _ = ∫⁻ ω, ∑' j, D ω {j} * ENNReal.ofReal B ∂P := (lintegral_tsum fun j => ((mD j).mul_const _).aemeasurable).symm
      _ = ∫⁻ _, ENNReal.ofReal B ∂P := lintegral_congr_ae (hD.mono fun ω h => by
          simp only
          rw [ENNReal.tsum_mul_right]
          have : ∑' j, D ω {j} = 1 := by
            have := lintegral_countable' (μ := D ω) fun _ => 1
            simpa using this.symm
          rw [this, one_mul])
      _ = _ := by simp
  exact (c.trans_lt ENNReal.ofReal_lt_top).ne
end Projection.Gibbs
#print axioms Projection.Gibbs.pi_split
#print axioms Projection.Gibbs.two_at
#print axioms Projection.Gibbs.tilt_split
#print axioms Projection.Gibbs.pair_draw
#print axioms Projection.Gibbs.perm_draw
#print axioms Projection.Gibbs.label_sum
