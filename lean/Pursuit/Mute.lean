import Pursuit.PairSplit
import Pursuit.Stir
/-! **Coordinates that are set to a default.** The coordinates in a set and the coordinates outside
it are independent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs

/-- The coordinates in `A` are set to their defaults. -/
def mute {I α : Type} (A : I → Prop) [DecidablePred A] (d : I → α) (x : I → α) : I → α := fun i => if A i then d i else x i

section mute
variable {I α : Type} [MeasurableSpace α] (A : I → Prop) [DecidablePred A] (d : I → α)

theorem mute_meas : Measurable (mute A d) := measurable_pi_lambda _ fun i => by
  by_cases h : A i
  · simp only [mute, h, if_true]; exact measurable_const
  · simp only [mute, h, if_false]; exact measurable_pi_apply i

omit [MeasurableSpace α] in
theorem mute_mute (x : I → α) : mute A d (mute A d x) = mute A d x := by
  funext i; simp only [mute]; split_ifs <;> rfl

variable [Fintype I]
/-- **The two parts are independent.** -/
theorem mute_split (μ : I → Measure α) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun x => (mute A d x, mute (fun i => ¬A i) d x)) (Measure.pi μ)
      (((Measure.pi μ).map (mute A d)).prod ((Measure.pi μ).map (mute (fun i => ¬A i) d))) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => α) A
  have he : MeasurePreserving e (Measure.pi μ) ((Measure.pi fun i : {i // A i} => μ i).prod (Measure.pi fun i : {i // ¬A i} => μ i)) := measurePreserving_piEquivPiSubtypeProd μ A
  let g₁ : ({i // A i} → α) → I → α := fun y i => if h : A i then y ⟨i, h⟩ else d i
  let g₂ : ({i // ¬A i} → α) → I → α := fun y i => if h : A i then d i else y ⟨i, h⟩
  have m₁ : Measurable g₁ := measurable_pi_lambda _ fun i => by
    by_cases h : A i
    · simp only [g₁, h, dif_pos]; exact measurable_pi_apply _
    · simp only [g₁, h, dif_neg, not_false_eq_true]; exact measurable_const
  have m₂ : Measurable g₂ := measurable_pi_lambda _ fun i => by
    by_cases h : A i
    · simp only [g₂, h, dif_pos]; exact measurable_const
    · simp only [g₂, h, dif_neg, not_false_eq_true]; exact measurable_pi_apply _
  have e₂ : mute A d = fun x => g₂ (e x).2 := by
    funext x i
    simp only [mute, g₂]
    split_ifs <;> rfl
  have e₁ : mute (fun i => ¬A i) d = fun x => g₁ (e x).1 := by
    funext x i
    simp only [mute, g₁]
    by_cases h : A i
    · simp only [h, not_true_eq_false, if_false, dif_pos]; rfl
    · simp only [h, not_false_eq_true, if_true, dif_neg]
  have p₂ := measurePreserving_snd.comp he
  have p₁ := measurePreserving_fst.comp he
  have a₂ : (Measure.pi μ).map (mute A d) = (Measure.pi fun i : {i // ¬A i} => μ i).map g₂ := by
    rw [e₂, ← p₂.map_eq, Measure.map_map m₂ p₂.measurable]; rfl
  have a₁ : (Measure.pi μ).map (mute (fun i => ¬A i) d) = (Measure.pi fun i : {i // A i} => μ i).map g₁ := by
    rw [e₁, ← p₁.map_eq, Measure.map_map m₁ p₁.measurable]; rfl
  have q₁ : IsProbabilityMeasure ((Measure.pi fun i : {i // A i} => μ i).map g₁) := Measure.isProbabilityMeasure_map m₁.aemeasurable
  have q₂ : IsProbabilityMeasure ((Measure.pi fun i : {i // ¬A i} => μ i).map g₂) := Measure.isProbabilityMeasure_map m₂.aemeasurable
  rw [a₁, a₂]
  have t := (MeasurePreserving.mk m₂ rfl : MeasurePreserving g₂ (Measure.pi fun i : {i // ¬A i} => μ i) _).prod (MeasurePreserving.mk m₁ rfl : MeasurePreserving g₁ (Measure.pi fun i : {i // A i} => μ i) _)
  have c := t.comp (Measure.measurePreserving_swap.comp he)
  have f : (fun x => (mute A d x, mute (fun i => ¬A i) d x)) = Prod.map g₂ g₁ ∘ Prod.swap ∘ e := by
    rw [e₁, e₂]; rfl
  rw [f]; exact c
end mute

section pairs
variable {Y₁ Y₂ Z₁ Z₂ Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace Y₁] [MeasurableSpace Y₂] [MeasurableSpace Z₁] [MeasurableSpace Z₂]

/-- Two independent splittings side by side. -/
theorem two_splits {μ : Measure Y} {ν : Measure Z} {μ₁ : Measure Y₁} {μ₂ : Measure Y₂} {ν₁ : Measure Z₁} {ν₂ : Measure Z₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    {f₁ : Y → Y₁} {f₂ : Y → Y₂} {g₁ : Z → Z₁} {g₂ : Z → Z₂}
    (hf : MeasurePreserving (fun y => (f₁ y, f₂ y)) μ (μ₁.prod μ₂)) (hg : MeasurePreserving (fun z => (g₁ z, g₂ z)) ν (ν₁.prod ν₂)) :
    MeasurePreserving (fun p : Y × Z => ((f₁ p.1, g₁ p.2), (f₂ p.1, g₂ p.2))) (μ.prod ν) ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) := by
  have h := skew_both (σ₁ := μ₁) (σ₂ := μ₂) (K := Kernel.const (Y₁ × Y₂) (ν₁.prod ν₂)) (K₁ := Kernel.const Y₁ ν₁) (K₂ := Kernel.const Y₂ ν₂) (T := id) measurable_id fun x => MeasurePreserving.id _
  rw [Measure.compProd_const, Measure.compProd_const, Measure.compProd_const] at h
  exact h.comp (hf.prod hg)
end pairs

/-- The size of the marks that are left. -/
theorem mass1_mute {ι : Type} [Fintype ι] (A : ι → Prop) [DecidablePred A] (x : ι → ℝ) : mass1 (mute A 0 x) ≤ mass1 x :=
  Finset.sum_le_sum fun i _ => by
    simp only [mute]
    split_ifs
    · simp
    · exact le_rfl

theorem mute_light {ι : Type} [Fintype ι] (A : ι → Prop) [DecidablePred A] {K : ℝ} (hK : 0 ≤ K) : Light ((gauss ι).map (mute A 0)) fun y => K * mass1 y := by
  have h := mass1_light (ι := ι) hK
  refine ⟨h.meas, h.nonneg, fun r => ?_⟩
  have m : Measurable fun x : ι → ℝ => Real.exp (r * (K * mass1 x)) := (h.meas.const_mul r).exp
  rw [integrable_map_measure m.aestronglyMeasurable (mute_meas A 0).aemeasurable]
  refine (h.fin |r|).mono' (m.comp (mute_meas A 0)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have a := h.nonneg (mute A 0 x)
  exact (mul_le_mul_of_nonneg_right (le_abs_self r) a).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mass1_mute A x) hK) (abs_nonneg _))
end Projection.Gibbs
#print axioms Projection.Gibbs.mute_split
#print axioms Projection.Gibbs.two_splits
#print axioms Projection.Gibbs.mute_light
