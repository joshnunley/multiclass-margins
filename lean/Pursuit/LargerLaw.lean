import Pursuit.Larger
/-! **The laws of the two frames.** The frame of a Gaussian array on an event for its Gram matrix has the
invariant law. The frame of the array with one more row is dominated by the invariant law, up to the
probability of the event. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r] {N : ℕ}

theorem half_borel : @Measurable _ _ (borel (Mat r)) (borel (Mat r)) half := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  exact (exists_half (r := r)).choose_spec.1

section meas
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)]

theorem half_meas : Measurable (half (r := r)) := by
  have e := BorelSpace.measurable_eq (α := Mat r)
  subst e
  exact half_borel

theorem inv_meas {A : Type} [MeasurableSpace A] {f : A → Mat r} (hf : Measurable f) : Measurable fun a => (f a)⁻¹ := by
  have d : Measurable fun a => (f a).det := (continuous_id.matrix_det).measurable.comp hf
  have j : Measurable fun a => (f a).adjugate := (continuous_id.matrix_adjugate).measurable.comp hf
  have e : (fun a => (f a)⁻¹) = fun a => (f a).det⁻¹ • (f a).adjugate := by funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [e]
  have : SecondCountableTopology (Mat r) := inferInstance
  exact (continuous_fst.smul continuous_snd).measurable.comp (d.inv.prodMk j)

/-- The positive definite matrices are a measurable set. -/
theorem posdef_meas : MeasurableSet {K : Mat r | K.PosDef} := by
  let _ : OrderClosedTopology (Mat r) := cone_closed
  have e : {K : Mat r | K.PosDef} = {K | 0 ≤ K} ∩ {K | K.det ≠ 0} := by
    ext K
    constructor
    · intro h; exact ⟨nonneg_iff_posSemidef.mpr h.posSemidef, h.det_pos.ne'⟩
    · rintro ⟨h1, h2⟩
      exact (nonneg_iff_posSemidef.mp h1).posDef_iff_det_ne_zero.mpr h2
  rw [e]
  exact (isClosed_le continuous_const continuous_id).measurableSet.inter (continuous_id.matrix_det.measurable (measurableSet_singleton 0).compl)

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

theorem polar_comp : Measurable fun G : Fin N × r → ℝ => arr G * (half (gram G))⁻¹ := by
  have : SecondCountableTopology (Mat r) := inferInstance
  have : SecondCountableTopology (Matrix (Fin N) r ℝ) := inferInstanceAs (SecondCountableTopology (Fin N → r → ℝ))
  exact (continuous_fst.matrix_mul continuous_snd).measurable.comp (arr_cont.measurable.prodMk (inv_meas (half_meas.comp gram_cont.measurable)))
end meas

theorem to_state {A : Type} [MeasurableSpace A] {f : A → St N r} (h : ∀ a γ, Measurable fun x => fr (f x) a γ) : Measurable f :=
  Measurable.subtype_mk (h := fun x => (f x).2) (measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun γ => h a γ)

theorem cast_meas [Nonempty (St N r)] : Measurable (cast (N := N) (r := r)) := by
  classical
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  let _ : MeasurableSpace (Matrix (Fin N) r ℝ) := borel _
  have _ : BorelSpace (Matrix (Fin N) r ℝ) := ⟨rfl⟩
  refine to_state fun a γ => ?_
  have e : (fun G : Fin N × r → ℝ => fr (cast G) a γ) = fun G => if (gram G).PosDef then (arr G * (half (gram G))⁻¹) a γ else fr (Classical.arbitrary (St N r)) a γ := by
    funext G
    by_cases h : (gram G).PosDef
    · rw [if_pos h, cast_fr h]; rfl
    · rw [if_neg h, cast, dif_neg h]
  rw [e]
  have p : Measurable fun G : Fin N × r → ℝ => (arr G * (half (gram G))⁻¹) a γ := (continuous_id.matrix_elem a γ).measurable.comp polar_comp
  exact Measurable.ite (gram_cont.measurable posdef_meas) p measurable_const

/-- The states as a measurable part of the matrices. -/
theorem fr_embed [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] : MeasurableEmbedding (fr (N := N) (r := r)) := by
  have : SecondCountableTopology (Matrix (Fin N) r ℝ) := inferInstanceAs (SecondCountableTopology (Fin N → r → ℝ))
  exact fr_all.measurableEmbedding fun u v h => Subtype.ext h

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

/-- Integrals of functions of the frame on an event for the Gram matrix. -/
theorem cast_int [Nonempty (St N r)] {ρ : Measure (St N r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr)) [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] {E : Set (Mat r)} (mE : MeasurableSet E) (hE : ∀ K ∈ E, K.PosDef)
    {f : St N r → ℝ≥0∞} (mf : Measurable f) : ∫⁻ G in {G | gram G ∈ E}, f (cast G) ∂gauss (Fin N × r) = gauss (Fin N × r) {G | gram G ∈ E} * ∫⁻ u, f u ∂ρ := by
  have : SecondCountableTopology (Matrix (Fin N) r ℝ) := inferInstanceAs (SecondCountableTopology (Fin N → r → ℝ))
  have pr : IsProbabilityMeasure (ρ.map fr) := Measure.isProbabilityMeasure_map fr_all.aemeasurable
  let F : Matrix (Fin N) r ℝ → ℝ≥0∞ := Function.extend fr f fun _ => 0
  have mF : Measurable F := fr_embed.measurable_extend mf measurable_const
  have e (u : St N r) : F (fr u) = f u := fr_embed.injective.extend_apply f _ u
  have p := polar mE (v := fun K => (half K)⁻¹) polar_comp (fun K hK => half_white (hE K hK)) inv mF
  rw [lintegral_map mF fr_all] at p
  simp only [e] at p
  rw [← p]
  have mS : MeasurableSet {G : Fin N × r → ℝ | gram G ∈ E} := gram_cont.measurable mE
  refine setLIntegral_congr_fun mS fun G hG => ?_
  change f (cast G) = F (polarOf G)
  rw [← e, cast_fr (hE _ hG)]

/-- **The law of the smaller frame.** -/
theorem cast_law [Nonempty (St N r)] (hN : 0 < N) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) {ρ : Measure (St N r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr))
    (hp : gauss (Fin N × r) {G | gram G ∈ tight N δ} ≠ 0) : MeasurePreserving cast (ProbabilityTheory.cond (gauss (Fin N × r)) {G | gram G ∈ tight N δ}) ρ := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  refine ⟨cast_meas, Measure.ext fun B hB => ?_⟩
  have h := cast_int inv (tight_closed (r := r) N δ).measurableSet (fun K hK => tight_pos hN δ1 δ0 hK) (f := B.indicator 1) (measurable_one.indicator hB)
  rw [lintegral_indicator_one hB] at h
  rw [Measure.map_apply cast_meas hB, ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, ← lintegral_indicator_one (cast_meas hB)]
  have e : ∫⁻ G, (cast ⁻¹' B).indicator 1 G ∂(gauss (Fin N × r)).restrict {G | gram G ∈ tight N δ} = ∫⁻ G in {G | gram G ∈ tight N δ}, B.indicator 1 (cast G) ∂gauss (Fin N × r) := rfl
  rw [e, h, ← mul_assoc, ENNReal.inv_mul_cancel hp (measure_ne_top _ _), one_mul]

variable [MeasurableSpace (Matrix (Fin (N + 1)) r ℝ)] [BorelSpace (Matrix (Fin (N + 1)) r ℝ)]

/-- **The law of the larger frame is dominated.** -/
theorem glue_below [Nonempty (St (N + 1) r)] {ρ : Measure (St (N + 1) r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr))
    {T : Set ((Fin N × r → ℝ) × (r → ℝ))} (hT : ∀ p ∈ T, (gram (glue p)).PosDef) {f : St (N + 1) r → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ p in T, f (cast (glue p)) ∂(gauss (Fin N × r)).prod (gauss r) ≤ ∫⁻ u, f u ∂ρ := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  have h := cast_int inv (posdef_meas (r := r)) (fun K hK => hK) mf
  have mS : MeasurableSet {G : Fin (N + 1) × r → ℝ | gram G ∈ {K : Mat r | K.PosDef}} := gram_cont.measurable posdef_meas
  have g := glue_law (N := N) (r := r)
  have q := g.setLIntegral_comp_preimage mS (mf.comp cast_meas)
  simp only [Function.comp_def] at q
  rw [← q] at h
  refine (lintegral_mono_set (fun p hp => hT p hp)).trans (h.le.trans ?_)
  exact mul_le_of_le_one_left zero_le prob_le_one
end Projection.Gibbs
#print axioms Projection.Gibbs.cast_law
#print axioms Projection.Gibbs.glue_below
