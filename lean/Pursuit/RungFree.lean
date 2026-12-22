import Pursuit.RungTest
/-! **The mean contribution of one row.** The mean log normalizer with the row is close to the mean
log normalizer without the row plus the mean value of the row on the tree. The error is the mean
distance between the covariances. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

section joined
variable {X X₁ X₂ P P₁ P₂ U : Type} [MeasurableSpace X] [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P] [MeasurableSpace P₁] [MeasurableSpace P₂] [MeasurableSpace U]
  {κ : Measure X} {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {k : ℕ} {s : Fin k → ℝ}
  {π₁ : X → X₁} {π₂ : X → X₂} {u₁ : P → P₁} {u₂ : P → P₂} {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {a₁ : P₁ → ℝ} {a₂ : P₂ → ℝ}
  {H₁ : P₁ × (Fin k → X₁) → U → ℝ} {h : P₂ × (Fin k → X₂) → ℝ}

/-- The value at the root is a sum. -/
theorem root_join (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (hπ : MeasurePreserving (fun x => (π₁ x, π₂ x)) κ (κ₁.prod κ₂))
    (mu1 : Measurable u₁) (mu2 : Measurable u₂) (l : Load b₁ a₁ H₁) (t : Tame b₂ a₂ h) :
    root κ s ρ (join π₁ π₂ u₁ u₂ H₁ h) = fun p => root κ₁ s ρ H₁ (u₁ p) + value κ₂ k s h (u₂ p) := by
  have t1 := (l.tame (ρ := ρ)).par mu1
  have t2 := t.par mu2
  have tb := t1.both t2
  rw [root, pool_join l]
  refine (value_comp (hb₁.both hb₂) hπ k s hs tb).trans ((value_both hb₁ hb₂ hs t1 t2).trans ?_)
  funext p
  rw [value_par κ₁ k s (pool ρ H₁) u₁, value_par κ₂ k s h u₂, root]
end joined

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure P₀} [IsProbabilityMeasure σ]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {σ₂ : Measure Y₂} [IsProbabilityMeasure σ₂]

/-- The mean value of the row on the tree. -/
def cell (σ₂ : Measure Y₂) (s : Fin k → ℝ) : ℝ := ∫ p, value (part fun i => ¬A i) k s R.bar p ∂σ₂.prod (part fun i => ¬A i)

theorem bar_value (hs : ∀ i, 0 < s i) : ∃ C : ℝ, Measurable (value (part fun i => ¬A i) k s R.bar) ∧ ∀ p, |value (part fun i => ¬A i) k s R.bar p| ≤ C := by
  obtain ⟨C, hC⟩ := value_ok (mute_light (fun i => ¬A i) (ι := ι) (le_refl (0:ℝ))) k s hs
  exact ⟨R.b + C, hC R.bar_tame⟩

theorem row_meas (m₂ : Measurable p₂) : Measurable fun z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ) => R.f (p₂ z.1.1) (R.feed z.1.2 z.2) :=
  R.f_meas.comp ((m₂.comp measurable_fst.fst).prodMk R.feed_meas)

theorem still_load (m₁ : Measurable p₁) (m₂ : Measurable p₂) :
    Load (fun y => R.C * mass1 y) (fun p : P₀ × (ι → ℝ) => (R.e + R.b) + R.C * mass1 p.2) (R.still p₁ p₂) where
  meas := by
    have e : R.still p₁ p₂ = fun z u => R.rest p₁ z u + R.f (p₂ z.1.1) (R.feed z.1.2 z.2) := funext fun z => funext fun u => R.still_eq z u
    rw [e]
    exact (R.rest_meas m₁).add ((R.row_meas m₂).comp measurable_fst)
  grow p x u := by
    rw [R.still_eq]
    exact (abs_add_le _ _).trans ((add_le_add ((R.rest_load m₁).grow p x u) (R.f_le (p₂ p.1) fun α => pair (R.a α) (Fin.cons p.2 x))).trans (le_of_eq (by ring)))

theorem live_load (m₁ : Measurable p₁) (m₂ : Measurable p₂) :
    Load (fun y => R.C * mass1 y) (fun p : P₀ × (ι → ℝ) => (R.e + R.b) + R.C * mass1 p.2) (R.live p₁ p₂) where
  meas := by
    have a : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => fun α => pair (R.t α q.2) (Fin.cons q.1.1.2 q.1.2 : Coef ι k) :=
      measurable_pi_lambda _ fun α => by
        have c := (pair_form (R.t_meas α)).comp (cons_state.prodMk measurable_snd : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((Fin.cons q.1.1.2 q.1.2 : Coef ι k), q.2))
        exact c
    exact (R.rest_meas m₁).add (R.f_meas.comp ((m₂.comp measurable_fst.fst.fst).prodMk a))
  grow p x u :=
    (abs_add_le _ _).trans ((add_le_add ((R.rest_load m₁).grow p x u) (R.f_le (p₂ p.1) fun α => pair (R.t α u) (Fin.cons p.2 x))).trans (le_of_eq (by ring)))

theorem root_mass (e C : ℝ) : Integrable (fun p : P₀ × (ι → ℝ) => e + C * mass1 p.2) (σ.prod (gauss ι)) :=
  (integrable_const _).add ((mass1_int.comp_snd _).const_mul _)

theorem root_rest (hs : ∀ i, 0 < s i) (m₁ : Measurable p₁) (p : P₀ × (ι → ℝ)) :
    root (gauss ι) s ρ (R.rest p₁) p = root (part A) s ρ R.core (p₁ p.1, mute A 0 p.2) := by
  have mu : Measurable fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2) := (m₁.comp measurable_fst).prodMk ((mute_meas A 0).comp measurable_snd)
  have hπ : MeasurePreserving (mute A 0) (gauss ι) (part A) := ⟨mute_meas A 0, rfl⟩
  have e : pool ρ (R.rest p₁) = fun z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ) => pool ρ R.core ((p₁ z.1.1, mute A 0 z.1.2), fun i => mute A 0 (z.2 i)) := by
    funext z
    have q (u : U) : R.rest p₁ z u = R.core ((p₁ z.1.1, mute A 0 z.1.2), fun i => mute A 0 (z.2 i)) u := by
      rw [rest, core, cons_mute, R.blind]
    simp only [pool, q]
  have t := (R.core_load.tame (ρ := ρ)).par mu
  rw [root, e, value_comp (mute_light A R.C0) hπ k s hs t, value_par (part A) k s (pool ρ R.core) fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2), root]

/-- **The second version of the row adds its value.** -/
theorem still_mean (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hs : ∀ i, 0 < s i) (h2 : MeasurePreserving p₂ σ σ₂) :
    ∫ ω, c.press ρ (R.still p₁ p₂) ω ∂(σ.prod (gauss ι)).prod c.μ = ∫ ω, c.press ρ (R.rest p₁) ω ∂(σ.prod (gauss ι)).prod c.μ + R.cell σ₂ s := by
  have hb := mass1_light (ι := ι) R.C0
  have a1 := (c.press_mean (ρ := ρ) hb hs (R.still_load m₁ m₂) (root_mass (σ := σ) (R.e + R.b) R.C)).2
  have a2 := (c.press_mean (ρ := ρ) hb hs (R.rest_load m₁) (root_mass (σ := σ) R.e R.C)).2
  have mu1 : Measurable fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2) := (m₁.comp measurable_fst).prodMk ((mute_meas A 0).comp measurable_snd)
  have mu2 : Measurable fun p : P₀ × (ι → ℝ) => (p₂ p.1, mute (fun i => ¬A i) 0 p.2) := (m₂.comp measurable_fst).prodMk ((mute_meas _ 0).comp measurable_snd)
  have e : root (gauss ι) s ρ (R.still p₁ p₂) = fun p => root (gauss ι) s ρ (R.rest p₁) p + value (part fun i => ¬A i) k s R.bar (p₂ p.1, mute (fun i => ¬A i) 0 p.2) := by
    funext p
    rw [R.root_rest hs m₁, still, root_join (mute_light A R.C0) (mute_light (fun i => ¬A i) (le_refl (0:ℝ))) hs (mute_split A 0 _) mu1 mu2 R.core_load R.bar_tame]
  obtain ⟨C, mv, hv⟩ := R.bar_value hs
  have i1 := root_int (ρ := ρ) hb hs (R.rest_load m₁) (root_mass (σ := σ) R.e R.C)
  have i2 : Integrable (fun p : P₀ × (ι → ℝ) => value (part fun i => ¬A i) k s R.bar (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) (σ.prod (gauss ι)) :=
    Integrable.of_bound (mv.comp mu2).aestronglyMeasurable C (Eventually.of_forall fun p => hv _)
  have hq : MeasurePreserving (fun p : P₀ × (ι → ℝ) => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) (σ.prod (gauss ι)) (σ₂.prod (part fun i => ¬A i)) :=
    h2.prod ⟨mute_meas _ 0, rfl⟩
  have j := integral_map (μ := σ.prod (gauss ι)) hq.measurable.aemeasurable mv.aestronglyMeasurable
  rw [hq.map_eq] at j
  rw [a1, a2, e, integral_add i1 i2, cell, j]
  ring

/-- **The mean contribution of a row.** -/
theorem row_free (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hd : ∀ j, c.dist j j = k) (hs : ∀ i, 0 < s i) (h2 : MeasurePreserving p₂ σ σ₂) :
    |∫ ω, c.press ρ (R.live p₁ p₂) ω ∂(σ.prod (gauss ι)).prod c.μ - (∫ ω, c.press ρ (R.rest p₁) ω ∂(σ.prod (gauss ι)).prod c.μ + R.cell σ₂ s)| ≤
      4 * (R.L ^ 2 * (Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1))) := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := base_ne c (ρ := ρ)
  let B := R.blend c hW ρ m₁ m₂
  have hE : B.Even := R.blend_even c hW m₁ m₂ hd
  set D := Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1) with hDd
  have hD : ∀ θ ∈ Icc 0 (Real.pi / 2), B.off θ ≤ D := fun θ _ => R.off_le c hW m₁ m₂ θ
  have D0 : 0 ≤ D := (B.off_nonneg 0).trans (R.off_le c hW m₁ m₂ 0)
  have t := hE.free_near (by positivity : (0:ℝ) ≤ Real.pi / 2) hD
  have f0 (ω) : B.free 0 ω = c.press ρ (R.live p₁ p₂) ω := by
    change Real.log (∫ z, Real.exp (B.E 0 ω z) ∂c.base ρ) = _
    rw [R.blend_live c hW m₁ m₂, Bush.press]
  have f1 (ω) : B.free (Real.pi / 2) ω = c.press ρ (R.still p₁ p₂) ω := by
    change Real.log (∫ z, Real.exp (B.E (Real.pi / 2) ω z) ∂c.base ρ) = _
    rw [R.blend_still c hW m₁ m₂, Bush.press]
  have hb := mass1_light (ι := ι) R.C0
  have i0 := (c.press_mean (ρ := ρ) hb hs (R.live_load m₁ m₂) (root_mass (σ := σ) (R.e + R.b) R.C)).1
  have i1 := (c.press_mean (ρ := ρ) hb hs (R.still_load m₁ m₂) (root_mass (σ := σ) (R.e + R.b) R.C)).1
  simp only [f0, f1] at t
  rw [show (ψ.pull (R.tag_meas c)).P = (σ.prod (gauss ι)).prod c.μ from hW.law, integral_sub i1 i0, R.still_mean c m₁ m₂ hs h2, sub_zero] at t
  have pi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have k0 : 0 ≤ 2 * (B.L ^ 2 * D) := by positivity
  rw [abs_sub_comm]
  refine t.trans ((mul_le_mul_of_nonneg_left pi4 k0).trans (le_of_eq ?_))
  change 2 * (R.L ^ 2 * D) * 2 = _
  ring
end Rung
end Projection.Gibbs
#print axioms Projection.Gibbs.root_join
#print axioms Projection.Gibbs.Rung.still_mean
#print axioms Projection.Gibbs.Rung.row_free
