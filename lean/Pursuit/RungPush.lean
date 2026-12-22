import Pursuit.RungFree
import Pursuit.Rig
/-! **The mean contribution of a row depends only on the marks it uses.** The value of a row on the
tree, and the mean of a function of its inputs at two leaves, written with independent Gaussian marks
in the space of the inputs. They no longer refer to the finite system. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

section canonical
variable {Y : Type} [MeasurableSpace Y] {κ κ' : Type} [Fintype κ] [Fintype κ'] {k : ℕ}

/-- Inputs that are linear in the marks of a branch. -/
def drive (C : κ → Coef κ' k) (x : κ' → ℝ) (z : Fin k → κ' → ℝ) (α : κ) : ℝ := pair (C α) (Fin.cons x z)

/-- A potential of such inputs. -/
def slab (h : Pot Y κ) (C : κ → Coef κ' k) (z : (Y × (κ' → ℝ)) × (Fin k → κ' → ℝ)) : ℝ := h.f z.1.1 (drive C z.1.2 z.2)

theorem drive_meas {Q : Type} [MeasurableSpace Q] (C : κ → Coef κ' k) : Measurable fun q : (Q × (κ' → ℝ)) × (Fin k → κ' → ℝ) => drive C q.1.2 q.2 :=
  measurable_pi_lambda _ fun α => by
    have c : Measurable fun q : (Q × (κ' → ℝ)) × (Fin k → κ' → ℝ) => (Fin.cons q.1.2 q.2 : Coef κ' k) := cons_meas.comp (measurable_fst.snd.prodMk measurable_snd)
    have a := (pair_form (U := Unit) (t := fun _ => C α) measurable_const).comp (c.prodMk measurable_const : Measurable fun q : (Q × (κ' → ℝ)) × (Fin k → κ' → ℝ) => ((Fin.cons q.1.2 q.2 : Coef κ' k), ()))
    exact a

theorem slab_tame (h : Pot Y κ) (C : κ → Coef κ' k) : Tame (fun y => 0 * mass1 y) (fun _ : Y × (κ' → ℝ) => h.b) (slab h C) where
  meas := h.f_meas.comp (measurable_fst.fst.prodMk (drive_meas C))
  grow p x := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    exact h.f_le _ _

/-- The mean value of a potential on the tree. -/
def cellOf (ν : Measure Y) (s : Fin k → ℝ) (h : Pot Y κ) (C : κ → Coef κ' k) : ℝ := ∫ p, value (gauss κ') k s (slab h C) p ∂ν.prod (gauss κ')

/-- The mean of a function of the inputs at two leaves with a given common depth. -/
def meanOf (ν : Measure Y) (s : Fin k → ℝ) (h : Pot Y κ) (C : κ → Coef κ' k) (g : Y → (κ → ℝ) → (κ → ℝ) → ℝ) (d : ℕ) : ℝ :=
  ∫ q, g q.1.1 (drive C q.1.2 q.2.1) (drive C q.1.2 q.2.2) ∂((ν.prod (gauss κ')) ⊗ₘ lanes (gauss κ') k s (slab h C) d)

theorem meanOf_le (ν : Measure Y) [IsProbabilityMeasure ν] {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (h : Pot Y κ) (C : κ → Coef κ' k) {g : Y → (κ → ℝ) → (κ → ℝ) → ℝ} {c : ℝ} (hc : ∀ y x x', |g y x x'| ≤ c) (d : ℕ) :
    |meanOf ν s h C g d| ≤ c := by
  have := (slab_tame h C).lanes (mass1_light (ι := κ') (le_refl (0:ℝ))) hs d
  have t := norm_integral_le_of_norm_le_const (μ := (ν.prod (gauss κ')) ⊗ₘ lanes (gauss κ') k s (slab h C) d)
    (f := fun q => g q.1.1 (drive C q.1.2 q.2.1) (drive C q.1.2 q.2.2)) (C := c) (Eventually.of_forall fun q => hc _ _ _)
  rw [probReal_univ, mul_one] at t
  exact t
end canonical

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ κ' : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] [Fintype κ'] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {s : Fin k → ℝ} {ν : Measure Y₂} [IsProbabilityMeasure ν] {e : κ' → ι} {h : Pot Y₂ κ} {C : κ → Coef κ' k}

theorem pick_marks (he : Function.Injective e) (hA : ∀ β, A (e β)) : MeasurePreserving (fun x : ι → ℝ => fun β => x (e β)) (part fun i => ¬A i) (gauss κ') := by
  have p := draw_sub (μ := gaussianReal 0 1) he
  refine ⟨p.measurable, ?_⟩
  rw [part, Measure.map_map p.measurable (mute_meas _ 0)]
  refine Eq.trans ?_ p.map_eq
  congr 1
  funext x β
  simp [mute, hA]

theorem bar_slab (hf : R.f = h.f) (hC : ∀ x z, R.feed x z = drive C (fun β => x (e β)) fun i β => z i (e β)) :
    R.bar = fun z => slab h C ((z.1.1, fun β => z.1.2 (e β)), fun i β => z.2 i (e β)) := by
  funext z
  have := hC z.1.2 z.2
  rw [slab, ← this, ← hf]; rfl

theorem to_root (e : κ' → ι) : Measurable fun p : Y₂ × (ι → ℝ) => (p.1, fun β => p.2 (e β)) :=
  measurable_fst.prodMk (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)

/-- **The value of the row.** -/
theorem cell_eq (hs : ∀ i, 0 < s i) (he : Function.Injective e) (hA : ∀ β, A (e β)) (hf : R.f = h.f) (hC : ∀ x z, R.feed x z = drive C (fun β => x (e β)) fun i β => z i (e β)) :
    R.cell ν s = cellOf ν s h C := by
  have hπ := pick_marks he hA
  have mu := to_root (Y₂ := Y₂) e
  have t := (slab_tame h C).par mu
  have hb := mass1_light (ι := κ') (le_refl (0:ℝ))
  have v : value (part fun i => ¬A i) k s R.bar = fun p => value (gauss κ') k s (slab h C) (p.1, fun β => p.2 (e β)) := by
    rw [R.bar_slab hf hC, value_comp hb hπ k s hs t, value_par (gauss κ') k s (slab h C) fun p : Y₂ × (ι → ℝ) => (p.1, fun β => p.2 (e β))]
  obtain ⟨c, hc⟩ := value_ok hb k s hs
  have mv := (hc (slab_tame h C)).1
  have q : MeasurePreserving (fun p : Y₂ × (ι → ℝ) => (p.1, fun β => p.2 (e β))) (ν.prod (part fun i => ¬A i)) (ν.prod (gauss κ')) := (MeasurePreserving.id ν).prod hπ
  have j := integral_map (μ := ν.prod (part fun i => ¬A i)) q.measurable.aemeasurable mv.aestronglyMeasurable
  rw [q.map_eq] at j
  rw [cell, v, cellOf, j]

/-- **The mean of a function of the inputs.** -/
theorem mean_eq (hs : ∀ i, 0 < s i) (he : Function.Injective e) (hA : ∀ β, A (e β)) (hf : R.f = h.f) (hC : ∀ x z, R.feed x z = drive C (fun β => x (e β)) fun i β => z i (e β))
    {g : Y₂ → (κ → ℝ) → (κ → ℝ) → ℝ} (mg : Measurable fun q : Y₂ × ((κ → ℝ) × (κ → ℝ)) => g q.1 q.2.1 q.2.2) (d : ℕ) : R.mean ν s g d = meanOf ν s h C g d := by
  have hπ := pick_marks he hA
  have mu := to_root (Y₂ := Y₂) e
  have T := slab_tame h C
  have t := T.par mu
  have hb := mass1_light (ι := κ') (le_refl (0:ℝ))
  have K := T.lanes hb hs d
  have K1 : IsMarkovKernel (lanes (part fun i => ¬A i) k s R.bar d) := R.bar_tame.lanes (mute_light (fun i => ¬A i) le_rfl) hs d
  have q : MeasurePreserving (fun p : Y₂ × (ι → ℝ) => (p.1, fun β => p.2 (e β))) (ν.prod (part fun i => ¬A i)) (ν.prod (gauss κ')) := (MeasurePreserving.id ν).prod hπ
  have mT : Measurable fun z : (Fin k → ι → ℝ) × (Fin k → ι → ℝ) => ((fun i β => z.1 i (e β), fun i β => z.2 i (e β)) : (Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)) :=
    ((all_meas hπ.measurable).comp measurable_fst).prodMk ((all_meas hπ.measurable).comp measurable_snd)
  have L (p : Y₂ × (ι → ℝ)) : MeasurePreserving (fun z : (Fin k → ι → ℝ) × (Fin k → ι → ℝ) => ((fun i β => z.1 i (e β), fun i β => z.2 i (e β)) : (Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)))
      (lanes (part fun i => ¬A i) k s R.bar d p) (lanes (gauss κ') k s (slab h C) d (p.1, fun β => p.2 (e β))) := by
    have a := lanes_comp hb hπ hs t d p
    rw [lanes_par hb hs T mu] at a
    rw [R.bar_slab hf hC]
    exact a
  have w := skew q L mT
  have md {Q : Type} [MeasurableSpace Q] : Measurable fun q : (Q × (κ' → ℝ)) × ((Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)) => (drive C q.1.2 q.2.1, drive C q.1.2 q.2.2) := by
    have a := (drive_meas (Q := Q) C).comp (measurable_fst.prodMk measurable_snd.fst : Measurable fun q : (Q × (κ' → ℝ)) × ((Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)) => (q.1, q.2.1))
    have b := (drive_meas (Q := Q) C).comp (measurable_fst.prodMk measurable_snd.snd : Measurable fun q : (Q × (κ' → ℝ)) × ((Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)) => (q.1, q.2.2))
    exact a.prodMk b
  have mG : Measurable fun q : (Y₂ × (κ' → ℝ)) × ((Fin k → κ' → ℝ) × (Fin k → κ' → ℝ)) => g q.1.1 (drive C q.1.2 q.2.1) (drive C q.1.2 q.2.2) :=
    mg.comp (measurable_fst.fst.prodMk md)
  have j := integral_map (μ := (ν.prod (part fun i => ¬A i)) ⊗ₘ lanes (part fun i => ¬A i) k s R.bar d) w.measurable.aemeasurable mG.aestronglyMeasurable
  rw [w.map_eq] at j
  rw [mean, meanOf, j]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [hC]
end Rung
end Projection.Gibbs
#print axioms Projection.Gibbs.Rung.cell_eq
#print axioms Projection.Gibbs.Rung.mean_eq
#print axioms Projection.Gibbs.meanOf_le
