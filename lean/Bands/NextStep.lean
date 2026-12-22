import Bands.PriceTrack
import Access.Slack

/-! The increments of the prediction problem of projection access in rank one: the next increment is
independent of what is known before it, and its average is the heat evolution. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix
namespace Band
open Access (Input inputs before Schedule Delayed)

variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- A coordinate of a centered Gaussian vector in one dimension. -/
lemma gauss_coord {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef) :
    (Access.gauss A).map (fun x => x 0) = gauss (A 0 0) := by
  have h0 : 0 ≤ A 0 0 := hA.diag_nonneg
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hc : Measurable fun x : Fin 1 → ℝ => x 0 := measurable_pi_apply 0
  rw [charFun_apply_real, integral_map hc.aemeasurable (by
    exact Continuous.aestronglyMeasurable (by fun_prop)), charFun_gaussianReal]
  have h := Access.char_gauss hA (fun _ => t)
  have e : ∀ x : Fin 1 → ℝ, (x ⬝ᵥ (fun _ => t) : ℝ) = t * x 0 := by
    intro x; simp [dotProduct, mul_comm]
  simp_rw [e] at h
  have e2 : ((fun _ => t : Fin 1 → ℝ) ⬝ᵥ A *ᵥ (fun _ => t) : ℝ) = t ^ 2 * A 0 0 := by
    simp [dotProduct, Matrix.mulVec]; ring
  rw [e2] at h
  push_cast at h ⊢
  rw [h]
  congr 1
  rw [Real.coe_toNNReal _ h0]
  ring

/-- A rescaled increment. -/
lemma gauss_scaled {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.PosSemidef) (c : ℝ) :
    (Access.gauss A).map (fun x => c * x 0) = gauss (c ^ 2 * A 0 0) := by
  have h0 : 0 ≤ A 0 0 := hA.diag_nonneg
  have h1 : (Access.gauss A).map (fun x => c * x 0) =
      ((Access.gauss A).map fun x => x 0).map (fun y => c * y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [h1, gauss_coord hA, gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext
  push_cast
  rw [Real.coe_toNNReal _ h0, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) h0)]

/-- Replacing one coordinate by an independent copy does not change a product law. -/
lemma pi_update {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, MeasurableSpace (V i)] (μ : ∀ i, Measure (V i)) [∀ i, IsProbabilityMeasure (μ i)]
    (j : ι) : ((Measure.pi μ).prod (μ j)).map (fun z => Function.update z.1 j z.2) =
      Measure.pi μ := by
  have hm : Measurable fun z : (∀ i, V i) × V j => Function.update z.1 j z.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp measurable_fst
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun z : (∀ i, V i) × V j => Function.update z.1 j z.2) ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s j univ)) ×ˢ (s j) := by
    ext z
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · rw [Function.update_of_ne hi]; simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h'
      · have := h i
        rw [Function.update_of_ne hi] at this
        rwa [Function.update_of_ne hi]
  rw [h1, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Function.update_self, measure_univ, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- The next increment is independent of a quantity known before it. -/
lemma fresh_of_bound (j : Fin J) {Y : Input 1 J → ℝ} (hY : Measurable[before 1 J j] Y) {f : ℝ → ℝ}
    (hf : Continuous f) {K : ℝ} (hK : ∀ x, ‖f x‖ ≤ K) (hS : Schedule J S) (c : ℝ) :
    ∫ p, f (Y p + c * p.2 j 0) ∂(inputs J S) =
      ∫ p, heat (c ^ 2 * (S (j + 1) - S j) 0 0) f (Y p) ∂(inputs J S) := by
  set γ : Fin J → Measure (Fin 1 → ℝ) := fun i => Access.gauss (S (i + 1) - S i) with hγ
  have hYm : Measurable Y := hY.mono (Access.before_le 1 J j) le_rfl
  have hG : Measurable[before 1 J j] fun p => (fun _ => Y p : Fin 1 → ℝ) :=
    @measurable_pi_lambda _ _ _ (before 1 J j) _ _ fun _ => hY
  let Φ : Input 1 J × (Fin 1 → ℝ) → Input 1 J := fun z => (z.1.1, Function.update z.1.2 j z.2)
  have hΦ : Measurable Φ := by
    refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun i => ?_)
    by_cases h : i = j
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)
  have h1 : ((inputs J S).prod (γ j)).map Φ = inputs J S := by
    have a : (inputs J S).prod (γ j) = (((volume : Measure unitInterval).prod
        ((Measure.pi γ).prod (γ j))).map MeasurableEquiv.prodAssoc.symm) := by
      rw [Access.inputs]
      have := (measurePreserving_prodAssoc (volume : Measure unitInterval) (Measure.pi γ)
        (γ j)).symm
      exact this.map_eq.symm
    have hu : Measurable fun z : (Fin J → Fin 1 → ℝ) × (Fin 1 → ℝ) =>
        Function.update z.1 j z.2 := by
      refine measurable_pi_iff.2 fun i => ?_
      by_cases h : i = j
      · subst h; simpa using measurable_snd
      · simp only [Function.update_of_ne h]
        exact (measurable_pi_apply i).comp measurable_fst
    rw [a, Measure.map_map hΦ (MeasurableEquiv.measurable _)]
    have b : Φ ∘ MeasurableEquiv.prodAssoc.symm = Prod.map id
        (fun z : (Fin J → Fin 1 → ℝ) × (Fin 1 → ℝ) => Function.update z.1 j z.2) := rfl
    rw [b, ← Measure.map_prod_map _ _ measurable_id hu, Measure.map_id, pi_update, Access.inputs]
  have hYΦ : ∀ z, Y (Φ z) = Y z.1 := fun z => by
    have := Access.eq_of_before hG (p := Φ z) (q := z.1) rfl fun i hi => by
      simp only [Φ]
      exact Function.update_of_ne (fun h => by rw [h] at hi; exact lt_irrefl _ hi) _ _
    exact congrFun this 0
  have hc : Measurable fun p : Input 1 J => p.2 j 0 := by fun_prop
  have hm : Measurable fun p : Input 1 J => f (Y p + c * p.2 j 0) :=
    hf.measurable.comp (hYm.add (hc.const_mul c))
  have hc2 : Measurable fun z : Input 1 J × (Fin 1 → ℝ) => z.2 0 := by fun_prop
  have hm2 : Measurable fun z : Input 1 J × (Fin 1 → ℝ) => f (Y z.1 + c * z.2 0) :=
    hf.measurable.comp ((hYm.comp measurable_fst).add (hc2.const_mul c))
  conv_lhs => rw [← h1]
  rw [integral_map hΦ.aemeasurable hm.aestronglyMeasurable]
  simp_rw [hYΦ]
  have e : ∀ z : Input 1 J × (Fin 1 → ℝ), (Φ z).2 j 0 = z.2 0 := fun z => by simp [Φ]
  simp_rw [e]
  rw [integral_prod _ (Integrable.of_bound hm2.aestronglyMeasurable K
    (Eventually.of_forall fun _ => hK _))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  have hc3 : Measurable fun x : Fin 1 → ℝ => c * x 0 := by fun_prop
  have hf3 : Continuous fun y => f (Y p + y) := hf.comp (by fun_prop)
  rw [heat, ← gauss_scaled (hS.mono j j.2) c,
    integral_map hc3.aemeasurable hf3.aestronglyMeasurable]

lemma fresh (j : Fin J) {Y : Input 1 J → ℝ} (hY : Measurable[before 1 J j] Y) {f : ℝ → ℝ}
    (hf : Profile f) (hS : Schedule J S) (c : ℝ) :
    ∫ p, f (Y p + c * p.2 j 0) ∂(inputs J S) =
      ∫ p, heat (c ^ 2 * (S (j + 1) - S j) 0 0) f (Y p) ∂(inputs J S) :=
  fresh_of_bound j hY hf.cont hf.bound hS c

/-- The heat evolution of a cosine. -/
lemma heat_cos {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heat t Real.cos x = Real.exp (-t / 2) * Real.cos x := by
  have h1 : gauss t = (gaussianReal 0 1).map (fun z => √t * z) := by
    rw [gauss, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    push_cast
    rw [Real.coe_toNNReal _ ht, Real.sq_sqrt ht, mul_one]
  rw [heat, h1, integral_map (by fun_prop) (by fun_prop), Access.Exposure.cos_gauss, Real.sq_sqrt ht]

end Band
