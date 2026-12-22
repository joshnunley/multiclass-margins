import Pursuit.SceneFlat
/-! **Two systems side by side.** The energy is a sum of two energies with separate marks and separate
states. The mean log normalizers add, and the common depth and two states of the first system have the
law that they have without the second system. A system with a dominated law of the state has a mean
log normalizer that is at most larger by a constant. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Observation
variable {X₁ X₂ P₁ P₂ U₁ U₂ : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P₁] [MeasurableSpace P₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
  {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂] {σ₁ : Measure P₁} {σ₂ : Measure P₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
  {ρ₁ : Measure U₁} {ρ₂ : Measure U₂} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {k : ℕ} {s : Fin k → ℝ}
  {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {a₁ : P₁ → ℝ} {a₂ : P₂ → ℝ} {H₁ : P₁ × (Fin k → X₁) → U₁ → ℝ} {H₂ : P₂ × (Fin k → X₂) → U₂ → ℝ}

/-- The sum of two energies with separate marks and states. -/
def twin (H₁ : P₁ × (Fin k → X₁) → U₁ → ℝ) (H₂ : P₂ × (Fin k → X₂) → U₂ → ℝ) (z : (P₁ × P₂) × (Fin k → X₁ × X₂)) (v : U₁ × U₂) : ℝ :=
  H₁ (z.1.1, fun i => (z.2 i).1) v.1 + H₂ (z.1.2, fun i => (z.2 i).2) v.2

theorem twin_load (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂) : Load (fun x : X₁ × X₂ => b₁ x.1 + b₂ x.2) (fun p : P₁ × P₂ => a₁ p.1 + a₂ p.2) (twin H₁ H₂) where
  meas := by
    have m1 : Measurable fun q : ((P₁ × P₂) × (Fin k → X₁ × X₂)) × (U₁ × U₂) => (((q.1.1.1, fun i => (q.1.2 i).1) : P₁ × (Fin k → X₁)), q.2.1) :=
      (measurable_fst.fst.fst.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst.snd).fst)).prodMk measurable_snd.fst
    have m2 : Measurable fun q : ((P₁ × P₂) × (Fin k → X₁ × X₂)) × (U₁ × U₂) => (((q.1.1.2, fun i => (q.1.2 i).2) : P₂ × (Fin k → X₂)), q.2.2) :=
      (measurable_fst.fst.snd.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst.snd).snd)).prodMk measurable_snd.snd
    exact (l₁.meas.comp m1).add (l₂.meas.comp m2)
  grow p x v := by
    refine (abs_add_le _ _).trans ((add_le_add (l₁.grow _ _ _) (l₂.grow _ _ _)).trans (le_of_eq ?_))
    simp only [Finset.sum_add_distrib]; ring

theorem pool_twin (l₂ : Load b₂ a₂ H₂) : pool (ρ₁.prod ρ₂) (twin H₁ H₂) = pool ρ₁ (join Prod.fst Prod.snd Prod.fst Prod.snd H₁ (pool ρ₂ H₂)) := by
  funext z
  have e : ∫ v, Real.exp (twin H₁ H₂ z v) ∂ρ₁.prod ρ₂ = (∫ v, Real.exp (H₁ (z.1.1, fun i => (z.2 i).1) v) ∂ρ₁) * ∫ v, Real.exp (H₂ (z.1.2, fun i => (z.2 i).2) v) ∂ρ₂ := by
    rw [← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => Real.exp_add _ _)
  have f : ∫ v, Real.exp (join Prod.fst Prod.snd Prod.fst Prod.snd H₁ (pool ρ₂ H₂) z v) ∂ρ₁ = Real.exp (pool ρ₂ H₂ (z.1.2, fun i => (z.2 i).2)) * ∫ v, Real.exp (H₁ (z.1.1, fun i => (z.2 i).1) v) ∂ρ₁ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => Real.exp_add _ _)
  rw [pool, e, pool, f, pool, Real.exp_log (integral_exp_pos (l₂.int _)), mul_comm]

/-- **The values add.** -/
theorem root_twin (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂) (p : P₁ × P₂) :
    root (κ₁.prod κ₂) s (ρ₁.prod ρ₂) (twin H₁ H₂) p = root κ₁ s ρ₁ H₁ p.1 + root κ₂ s ρ₂ H₂ p.2 := by
  rw [root, pool_twin l₂]
  exact congrFun (root_join (ρ := ρ₁) hb₁ hb₂ hs (MeasurePreserving.id (κ₁.prod κ₂)) measurable_fst measurable_snd l₁ (l₂.tame (ρ := ρ₂))) p

theorem pair_pull {Z Z' : Type} [MeasurableSpace Z] [MeasurableSpace Z'] {f : Z → Z'} {μ : Measure Z} {ν : Measure Z'} (h : MeasurePreserving f μ ν) {g : Z' → ℝ} (m : Measurable g) : ∫ z, g (f z) ∂μ = ∫ z, g z ∂ν := by
  have j := integral_map (μ := μ) h.measurable.aemeasurable m.aestronglyMeasurable
  rw [h.map_eq] at j; exact j.symm

/-- **The mean log normalizers add.** -/
theorem Bush.twin_level (c : Bush (κ₁.prod κ₂) k s) (c₁ : Bush κ₁ k s) (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂) (ha₁ : Integrable a₁ σ₁) (ha₂ : Integrable a₂ σ₂) :
    ∫ ω, c.press (ρ₁.prod ρ₂) (twin H₁ H₂) ω ∂(σ₁.prod σ₂).prod c.μ - c.lift = (∫ ω, c₁.press ρ₁ H₁ ω ∂σ₁.prod c₁.μ - c₁.lift) + ∫ p, root κ₂ s ρ₂ H₂ p ∂σ₂ := by
  have ha : Integrable (fun p : P₁ × P₂ => a₁ p.1 + a₂ p.2) (σ₁.prod σ₂) := (ha₁.comp_fst σ₂).add (ha₂.comp_snd σ₁)
  have i1 := root_int (ρ := ρ₁) hb₁ hs l₁ ha₁
  have i2 := root_int (ρ := ρ₂) hb₂ hs l₂ ha₂
  rw [(c.press_mean (hb₁.both hb₂) hs (twin_load l₁ l₂) ha).2, (c₁.press_mean hb₁ hs l₁ ha₁).2, add_sub_cancel_right, add_sub_cancel_right]
  simp only [root_twin hb₁ hb₂ hs l₁ l₂]
  rw [integral_add (i1.comp_fst σ₂) (i2.comp_snd σ₁), integral_fun_fst (f := root κ₁ s ρ₁ H₁), integral_fun_snd (f := root κ₂ s ρ₂ H₂)]
  simp

theorem tilt_first {h₁ : U₁ → ℝ} {h₂ : U₂ → ℝ} (m₁ : Measurable h₁) (m₂ : Measurable h₂) (i₁ : Integrable (fun v => Real.exp (h₁ v)) ρ₁) (i₂ : Integrable (fun v => Real.exp (h₂ v)) ρ₂) (C : ℝ) :
    MeasurePreserving Prod.fst ((ρ₁.prod ρ₂).tilted fun v => h₁ v.1 + h₂ v.2) (ρ₁.tilted fun v => C + h₁ v) := by
  rw [tilted_shift]
  have z1 := integral_exp_pos i₁
  have z2 := integral_exp_pos i₂
  have e : ∫ v, Real.exp (h₁ v.1 + h₂ v.2) ∂ρ₁.prod ρ₂ = (∫ v, Real.exp (h₁ v) ∂ρ₁) * ∫ v, Real.exp (h₂ v) ∂ρ₂ := by
    rw [← integral_prod_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => Real.exp_add _ _)
  have d : (ρ₁.prod ρ₂).tilted (fun v => h₁ v.1 + h₂ v.2) = (ρ₁.tilted h₁).prod (ρ₂.tilted h₂) := by
    have n1 : Measurable fun v => ENNReal.ofReal (Real.exp (h₁ v) / ∫ v, Real.exp (h₁ v) ∂ρ₁) := (m₁.exp.div_const _).ennreal_ofReal
    have n2 : Measurable fun v => ENNReal.ofReal (Real.exp (h₂ v) / ∫ v, Real.exp (h₂ v) ∂ρ₂) := (m₂.exp.div_const _).ennreal_ofReal
    have := isProbabilityMeasure_tilted i₁
    have := isProbabilityMeasure_tilted i₂
    have s2 : SFinite (ρ₂.withDensity fun v => ENNReal.ofReal (Real.exp (h₂ v) / ∫ v, Real.exp (h₂ v) ∂ρ₂)) := inferInstanceAs (SFinite (ρ₂.tilted h₂))
    rw [Measure.tilted, Measure.tilted, Measure.tilted, prod_withDensity n1 n2]
    congr 1
    funext v
    rw [← ENNReal.ofReal_mul (by positivity), e, Real.exp_add]
    congr 1
    field_simp
  have := isProbabilityMeasure_tilted i₂
  have := isProbabilityMeasure_tilted i₁
  rw [d]
  exact measurePreserving_fst

/-- The common depth and two states of the first system. -/
theorem pair_twin (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂) (d : ℕ) {f : U₁ × U₁ → ℝ} (mf : Measurable f) :
    ∫ q, f (q.2.1.1, q.2.2.1) ∂pairLaw (κ₁.prod κ₂) s (ρ₁.prod ρ₂) (twin H₁ H₂) (σ₁.prod σ₂) d = ∫ q, f q.2 ∂pairLaw κ₁ s ρ₁ H₁ σ₁ d := by
  set h := pool ρ₂ H₂ with hh
  set J := join Prod.fst Prod.snd Prod.fst Prod.snd H₁ h with hJ
  have t := l₂.tame (ρ := ρ₂)
  have L := twin_load l₁ l₂
  have lJ : Measurable (Function.uncurry J) := by
    have m1 : Measurable fun q : ((P₁ × P₂) × (Fin k → X₁ × X₂)) × U₁ => (((q.1.1.1, fun i => (q.1.2 i).1) : P₁ × (Fin k → X₁)), q.2) :=
      (measurable_fst.fst.fst.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst.snd).fst)).prodMk measurable_snd
    have m2 : Measurable fun q : ((P₁ × P₂) × (Fin k → X₁ × X₂)) × U₁ => ((q.1.1.2, fun i => (q.1.2 i).2) : P₂ × (Fin k → X₂)) :=
      measurable_fst.fst.snd.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_fst.snd).snd)
    exact (t.meas.comp m2).add (l₁.meas.comp m1)
  -- the states
  have D := L.duo_markov (ρ := ρ₁.prod ρ₂)
  have M := L.markov (ρ := ρ₁.prod ρ₂)
  have w (z : (P₁ × P₂) × (Fin k → X₁ × X₂)) : MeasurePreserving Prod.fst (post (ρ₁.prod ρ₂) (twin H₁ H₂) z) (post ρ₁ J z) := by
    rw [post_apply L.meas, post_apply lJ]
    exact tilt_first (l₁.at _) (l₂.at _) (l₁.int _) (l₂.int _) _
  have M' : IsMarkovKernel (post ρ₁ J) := ⟨fun z => by rw [← (w z).map_eq]; exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable⟩
  have D' : IsMarkovKernel (duo ρ₁ J) := by unfold duo; infer_instance
  have dj (q) : duo ρ₁ J q = (post ρ₁ J (q.1, q.2.1)).prod (post ρ₁ J (q.1, q.2.2)) := by rw [duo, Kernel.prod_apply]; rfl
  have T1 : Measurable fun v : (U₁ × U₂) × (U₁ × U₂) => (v.1.1, v.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  have K := (L.tame (ρ := ρ₁.prod ρ₂)).lanes (hb₁.both hb₂) hs d
  have c := skew (K := duo (ρ₁.prod ρ₂) (twin H₁ H₂)) (K' := duo ρ₁ J) (MeasurePreserving.id ((σ₁.prod σ₂) ⊗ₘ lanes (κ₁.prod κ₂) k s (pool (ρ₁.prod ρ₂) (twin H₁ H₂)) d)) (T := fun v : (U₁ × U₂) × (U₁ × U₂) => (v.1.1, v.2.1)) (fun q => by
    rw [L.duo_apply, dj]
    exact (w (q.1, q.2.1)).prod (w (q.1, q.2.2))) T1
  have c2 := pair_split (σ := σ₁.prod σ₂) (σ₁ := σ₁) (σ₂ := σ₂) (ρ := ρ₁) hb₁ hb₂ hs (MeasurePreserving.id (κ₁.prod κ₂)) (MeasurePreserving.id (σ₁.prod σ₂)) l₁ t lJ d
  have e : ((σ₁.prod σ₂) ⊗ₘ lanes (κ₁.prod κ₂) k s (pool (ρ₁.prod ρ₂) (twin H₁ H₂)) d) ⊗ₘ duo ρ₁ J = pairLaw (κ₁.prod κ₂) s ρ₁ J (σ₁.prod σ₂) d := by rw [pairLaw, pool_twin l₂]
  rw [e] at c
  have K1 := (l₁.tame (ρ := ρ₁)).lanes hb₁ hs d
  have K2 := t.lanes hb₂ hs d
  have := l₁.pair_prob (ρ := ρ₁) (σ := σ₁) hb₁ hs d
  have c3 := measurePreserving_fst (μ := pairLaw κ₁ s ρ₁ H₁ σ₁ d) (ν := σ₂ ⊗ₘ lanes κ₂ k s h d)
  have c4 := (c3.comp c2).comp c
  have mg : Measurable fun q : (P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U₁ × U₁) => f q.2 := mf.comp measurable_snd
  exact pair_pull c4 mg

/-- **Averages over the first system.** -/
theorem Bush.twin_two (c : Bush (κ₁.prod κ₂) k s) (c₁ : Bush κ₁ k s) (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂)
    {Ψ : ℕ → U₁ × U₁ → ℝ} (mΨ : ∀ d, Measurable (Ψ d)) {B : ℝ} (hΨ : ∀ d q, |Ψ d q| ≤ B) :
    draws ((σ₁.prod σ₂).prod c.μ) (fun ω => (c.base (ρ₁.prod ρ₂)).tilted (c.energy (twin H₁ H₂) ω)) 2 (fun _ z => Ψ (c.dist (z 0).1 (z 1).1) ((z 0).2.1, (z 1).2.1)) =
      draws (σ₁.prod c₁.μ) (fun ω => (c₁.base ρ₁).tilted (c₁.energy H₁ ω)) 2 fun _ z => Ψ (c₁.dist (z 0).1 (z 1).1) ((z 0).2, (z 1).2) := by
  have mt : Measurable fun v : (U₁ × U₂) × (U₁ × U₂) => (v.1.1, v.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  rw [c.two_draw (σ := σ₁.prod σ₂) (ρ := ρ₁.prod ρ₂) (hb₁.both hb₂) h0 h1 hm (twin_load l₁ l₂) (Ψ := fun d v => Ψ d (v.1.1, v.2.1)) (fun d => (mΨ d).comp mt) (B := B) fun d q => hΨ d _,
    c₁.two_draw (σ := σ₁) (ρ := ρ₁) hb₁ h0 h1 hm l₁ mΨ hΨ]
  exact integral_congr_ae (Eventually.of_forall fun x => pair_twin hb₁ hb₂ h0 l₁ l₂ _ (mΨ _))

/-- The recursion is monotone. -/
theorem value_rise (h : Light κ₁ b₁) (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) {P : Type} [MeasurableSpace P] {a a' : P → ℝ} {f g : P × (Fin k → X₁) → ℝ} (hf : Tame b₁ a f) (hg : Tame b₁ a' g) {c : ℝ}
    (hc : ∀ z, f z ≤ g z + c) (p : P) : value κ₁ k s f p ≤ value κ₁ k s g p + c := by
  induction k generalizing P with
  | zero => exact hc _
  | succ k ih =>
    have q (x : X₁) := ih (Fin.tail s) (fun i => hs _) hf.shift hg.shift (fun z => hc _) (p, x)
    exact up_le_add (hf.shift.finite h (fun i => hs _) (hs 0) p) (hg.shift.finite h (fun i => hs _) (hs 0) p) q

/-- **A dominated law of the state.** -/
theorem Bush.level_below (c : Bush κ₁ k s) (hb₁ : Light κ₁ b₁) (hs : ∀ i, 0 < s i) (l₁ : Load b₁ a₁ H₁) (ha₁ : Integrable a₁ σ₁) {ρ' : Measure U₁} [IsProbabilityMeasure ρ'] {C : ℝ} (C0 : 0 < C)
    (dom : ∀ f : U₁ → ℝ≥0∞, Measurable f → ∫⁻ v, f v ∂ρ' ≤ ENNReal.ofReal C * ∫⁻ v, f v ∂ρ₁) :
    ∫ ω, c.press ρ' H₁ ω ∂σ₁.prod c.μ ≤ ∫ ω, c.press ρ₁ H₁ ω ∂σ₁.prod c.μ + Real.log C := by
  have one (z) : pool ρ' H₁ z ≤ pool ρ₁ H₁ z + Real.log C := by
    have z0 := integral_exp_pos (l₁.int (ρ := ρ') z)
    have z1 := integral_exp_pos (l₁.int (ρ := ρ₁) z)
    have e : ∫ v, Real.exp (H₁ z v) ∂ρ' ≤ C * ∫ v, Real.exp (H₁ z v) ∂ρ₁ := by
      have d := dom (fun v => ENNReal.ofReal (Real.exp (H₁ z v))) (l₁.at z).exp.ennreal_ofReal
      rw [← ofReal_integral_eq_lintegral_ofReal (l₁.int z) (Eventually.of_forall fun _ => (Real.exp_pos _).le), ← ofReal_integral_eq_lintegral_ofReal (l₁.int z) (Eventually.of_forall fun _ => (Real.exp_pos _).le),
        ← ENNReal.ofReal_mul C0.le] at d
      exact (ENNReal.ofReal_le_ofReal_iff (mul_pos C0 z1).le).mp d
    have l := Real.log_le_log z0 e
    rw [Real.log_mul C0.ne' z1.ne'] at l
    unfold pool; linarith
  rw [(c.press_mean hb₁ hs l₁ ha₁).2, (c.press_mean hb₁ hs l₁ ha₁).2]
  have i1 := root_int (ρ := ρ') hb₁ hs l₁ ha₁
  have i2 := root_int (ρ := ρ₁) hb₁ hs l₁ ha₁
  have m := integral_mono i1 (i2.add (integrable_const (Real.log C))) fun p => value_rise hb₁ k s hs (l₁.tame (ρ := ρ')) (l₁.tame (ρ := ρ₁)) one p
  rw [integral_add' i2 (integrable_const _), integral_const, probReal_univ, one_smul] at m
  linarith
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.twin_level
#print axioms Projection.Gibbs.Bush.twin_two
#print axioms Projection.Gibbs.Bush.level_below
