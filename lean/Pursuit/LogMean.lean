import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
/-! Logarithmic means and their compositions. A step of mass `m` averages
`exp (m f)` and takes the logarithm divided by `m`; mass zero is the mean. -/
open MeasureTheory Set
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
section one
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Logarithmic mean of mass `m`. -/
def lm (m : ℝ) (γ : Measure Ω) (u : Ω → ℝ) : ℝ :=
  if m = 0 then ∫ g, u g ∂γ else m⁻¹ * Real.log (∫ g, Real.exp (m * u g) ∂γ)

/-- Bounded and measurable. -/
def Bdd (u : Ω → ℝ) : Prop := Measurable u ∧ ∃ B, ∀ g, |u g| ≤ B

variable {γ : Measure Ω} [IsProbabilityMeasure γ] {u v w : Ω → ℝ} {m c : ℝ}

theorem Bdd.int (h : Bdd u) : Integrable u γ := by
  obtain ⟨hm, B, hB⟩ := h
  exact Integrable.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

theorem Bdd.comp {f : ℝ → ℝ} (hf : Continuous f) (h : Bdd u) : Bdd (fun g => f (u g)) := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).exists_bound_of_continuousOn hf.continuousOn
  exact ⟨hf.measurable.comp hm, C, fun g => hC _ (abs_le.mp (hB g))⟩

theorem Bdd.add (h : Bdd u) (k : Bdd v) : Bdd (fun g => u g + v g) := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨km, C, hC⟩ := k
  exact ⟨hm.add km, B + C, fun g => (abs_add_le _ _).trans (add_le_add (hB g) (hC g))⟩

theorem Bdd.neg (h : Bdd u) : Bdd (fun g => -u g) := h.comp continuous_neg
theorem Bdd.sub (h : Bdd u) (k : Bdd v) : Bdd (fun g => u g - v g) := by
  simpa [sub_eq_add_neg] using h.add k.neg
theorem Bdd.mul (h : Bdd u) (k : Bdd v) : Bdd (fun g => u g * v g) := by
  obtain ⟨hm, B, hB⟩ := h
  obtain ⟨km, C, hC⟩ := k
  refine ⟨hm.mul km, B * C, fun g => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hB g) (hC g) (abs_nonneg _) ((abs_nonneg _).trans (hB g))
theorem Bdd.const (c : ℝ) : Bdd (fun _ : Ω => c) := ⟨measurable_const, |c|, fun _ => le_rfl⟩
theorem Bdd.exp (h : Bdd u) (m : ℝ) : Bdd (fun g => Real.exp (m * u g)) :=
  h.comp (f := fun x => Real.exp (m * x)) (by fun_prop)

theorem exp_int_pos (h : Bdd u) : 0 < ∫ g, Real.exp (m * u g) ∂γ :=
  integral_exp_pos (h.exp m).int

theorem lm_const (m c : ℝ) : lm m γ (fun _ => c) = c := by
  unfold lm
  split_ifs with h
  · simp
  · simp [Real.log_exp, h]

theorem lm_le (hm : 0 ≤ m) (hu : Bdd u) (hv : Bdd v) (h : ∀ g, u g ≤ v g + c) :
    lm m γ u ≤ lm m γ v + c := by
  unfold lm
  split_ifs with h0
  · have := integral_mono (μ := γ) hu.int (hv.add (Bdd.const c)).int h
    rwa [integral_add hv.int (Bdd.const c).int, integral_const, probReal_univ, one_smul] at this
  · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
    have e : ∫ g, Real.exp (m * u g) ∂γ ≤ Real.exp (m * c) * ∫ g, Real.exp (m * v g) ∂γ := by
      rw [← integral_const_mul]
      refine integral_mono (hu.exp m).int ((hv.exp m).int.const_mul _) fun g => ?_
      simp only
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (h g) hm]
    have := Real.log_le_log (exp_int_pos hu) e
    rw [Real.log_mul (Real.exp_pos _).ne' (exp_int_pos hv).ne', Real.log_exp] at this
    calc m⁻¹ * Real.log (∫ g, Real.exp (m * u g) ∂γ)
        ≤ m⁻¹ * (m * c + Real.log (∫ g, Real.exp (m * v g) ∂γ)) :=
          mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hm)
      _ = _ := by field_simp; ring

theorem lm_bound (hm : 0 ≤ m) (hu : Bdd u) {B : ℝ} (h : ∀ g, |u g| ≤ B) : |lm m γ u| ≤ B := by
  rw [abs_le]
  constructor
  · have := lm_le (γ := γ) (v := u) hm (Bdd.const (-B)) hu (c := 0)
      (fun g => by have := (abs_le.mp (h g)).1; linarith)
    rw [lm_const] at this; linarith
  · have := lm_le (γ := γ) (v := fun _ => B) hm hu (Bdd.const B) (c := 0)
      (fun g => by have := (abs_le.mp (h g)).2; linarith)
    rw [lm_const] at this; linarith

/-- The increment of a logarithmic mean of mass at most one is controlled by
an ordinary average under one tilted law. -/
theorem lm_tilt (hm : 0 ≤ m) (hm1 : m ≤ 1) (hu : Bdd u) (hv : Bdd v) :
    Real.exp (lm m γ u - lm m γ v) ≤ ∫ g, Real.exp (u g - v g) ∂(γ.tilted fun g => m * v g) := by
  have hi : Integrable (fun g => Real.exp (m * v g)) γ := (hv.exp m).int
  have hp : IsProbabilityMeasure (γ.tilted fun g => m * v g) := isProbabilityMeasure_tilted hi
  have hd := hu.sub hv
  have he : Bdd (fun g => Real.exp (u g - v g)) := hd.comp Real.continuous_exp
  by_cases h0 : m = 0
  · subst h0
    have ht : γ.tilted (fun g => 0 * v g) = γ := by simp
    rw [ht]
    simp only [lm, if_true]
    rw [← integral_sub hu.int hv.int]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => mem_univ _) hd.int he.int
  · have hm' : 0 < m := lt_of_le_of_ne hm (Ne.symm h0)
    have key := (Real.concaveOn_rpow hm hm1).le_map_integral (μ := γ.tilted fun g => m * v g)
      (f := fun g => Real.exp (u g - v g)) (Real.continuous_rpow_const hm).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) he.int
      (by
        have : (fun x : ℝ => x ^ m) ∘ (fun g => Real.exp (u g - v g)) =
            fun g => Real.exp (m * (u g - v g)) := by
          ext g; simp only [Function.comp]; rw [← Real.exp_mul, mul_comm]
        rw [this]; exact (hd.exp m).int)
    have e : ∫ g, Real.exp (u g - v g) ^ m ∂(γ.tilted fun g => m * v g) =
        (∫ g, Real.exp (m * u g) ∂γ) / ∫ g, Real.exp (m * v g) ∂γ := by
      rw [integral_tilted, ← integral_div]
      refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
      simp only [smul_eq_mul]
      rw [← Real.exp_mul, div_mul_eq_mul_div, ← Real.exp_add]
      congr 2; ring
    rw [e] at key
    have hA := exp_int_pos (γ := γ) (m := m) hu
    have hB := exp_int_pos (γ := γ) (m := m) hv
    have hI : 0 ≤ ∫ g, Real.exp (u g - v g) ∂(γ.tilted fun g => m * v g) :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have h3 := Real.rpow_le_rpow (div_pos hA hB).le key (inv_nonneg.mpr hm)
    rw [← Real.rpow_mul hI, mul_inv_cancel₀ h0, Real.rpow_one] at h3
    refine le_trans (le_of_eq ?_) h3
    simp only [lm, h0, if_false]
    rw [Real.rpow_def_of_pos (div_pos hA hB), Real.log_div hA.ne' hB.ne']
    congr 1; ring

/-- The two-point curvature bound is preserved by a step of mass at most one. -/
theorem lm_pair (hm : 0 ≤ m) (hm1 : m ≤ 1) (hu : Bdd u) (hw : Bdd w) (hv : Bdd v)
    (h : ∀ g, Real.exp (u g - v g) + Real.exp (w g - v g) ≤ c) :
    Real.exp (lm m γ u - lm m γ v) + Real.exp (lm m γ w - lm m γ v) ≤ c := by
  have hp : IsProbabilityMeasure (γ.tilted fun g => m * v g) :=
    isProbabilityMeasure_tilted (hv.exp m).int
  have hu' : Bdd (fun g => Real.exp (u g - v g)) := (hu.sub hv).comp Real.continuous_exp
  have hw' : Bdd (fun g => Real.exp (w g - v g)) := (hw.sub hv).comp Real.continuous_exp
  refine (add_le_add (lm_tilt hm hm1 hu hv) (lm_tilt hm hm1 hw hv)).trans ?_
  rw [← integral_add hu'.int hw'.int]
  refine (integral_mono (hu'.add hw').int (Bdd.const c).int h).trans ?_
  simp
end one

section chain
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]

/-- Bounded with the one-sided form of a Lipschitz bound. -/
structure Tame (L B : ℝ) (f : F → ℝ) : Prop where
  lip : ∀ x y, f x ≤ f y + L * ‖x - y‖
  bdd : ∀ x, |f x| ≤ B

/-- Composition of steps; the head of the list acts last. -/
def chain : List (ℝ × Measure F) → (F → ℝ) → F → ℝ
  | [], f => f
  | s :: l, f => fun x => lm s.1 s.2 (fun g => chain l f (x + g))

/-- Nonnegative masses and probability laws. -/
def Good (l : List (ℝ × Measure F)) : Prop := ∀ s ∈ l, 0 ≤ s.1 ∧ IsProbabilityMeasure s.2

theorem Tame.continuous {L B : ℝ} {f : F → ℝ} (h : Tame L B f) : Continuous f := by
  have hL : LipschitzWith L.toNNReal f := LipschitzWith.of_le_add_mul _ fun x y => by
    refine (h.lip x y).trans (add_le_add le_rfl ?_)
    rw [dist_eq_norm]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (norm_nonneg _)
  exact hL.continuous

theorem Tame.bdd_shift {L B : ℝ} {f : F → ℝ} (h : Tame L B f) (x : F) : Bdd (fun g => f (x + g)) :=
  ⟨(h.continuous.comp (continuous_const.add continuous_id)).measurable, B, fun _ => h.bdd _⟩

theorem lm_tame {L B : ℝ} {f : F → ℝ} (h : Tame L B f) {m : ℝ} (hm : 0 ≤ m) (γ : Measure F)
    [IsProbabilityMeasure γ] : Tame L B (fun x => lm m γ (fun g => f (x + g))) where
  lip x y := lm_le hm (h.bdd_shift x) (h.bdd_shift y) fun a => by
    have := h.lip (x + a) (y + a); rwa [add_sub_add_right_eq_sub] at this
  bdd x := lm_bound hm (h.bdd_shift x) fun _ => h.bdd _

theorem chain_tame {L B : ℝ} {f : F → ℝ} (h : Tame L B f) : ∀ {l : List (ℝ × Measure F)}, Good l →
    Tame L B (chain l f)
  | [], _ => h
  | s :: l, hl => by
    have := (hl s List.mem_cons_self).2
    exact lm_tame (chain_tame h fun t ht => hl t (List.mem_cons_of_mem _ ht)) (hl s List.mem_cons_self).1 s.2

/-- Comparison of two chains with the same steps. -/
theorem chain_le {L B L' B' c : ℝ} {f g : F → ℝ} (hf : Tame L B f) (hg : Tame L' B' g) :
    ∀ {l : List (ℝ × Measure F)}, Good l → ∀ {x y : F}, (∀ u, f (x + u) ≤ g (y + u) + c) →
      chain l f x ≤ chain l g y + c
  | [], _, x, y, h => by simpa [chain] using h 0
  | s :: l, hl, x, y, h => by
    have := (hl s List.mem_cons_self).2
    have hl' : Good l := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    refine lm_le (hl s List.mem_cons_self).1 ((chain_tame hf hl').bdd_shift x)
      ((chain_tame hg hl').bdd_shift y) fun a => chain_le hf hg hl' fun u => ?_
    rw [add_assoc, add_assoc]; exact h _

/-- The curvature bound passes through a chain of masses at most one. -/
theorem chain_pair {L B c : ℝ} {f f₁ f₂ : F → ℝ} (hf : Tame L B f) (h₁ : Tame L B f₁) (h₂ : Tame L B f₂)
    (h : ∀ x, Real.exp (f₁ x - f x) + Real.exp (f₂ x - f x) ≤ c) :
    ∀ {l : List (ℝ × Measure F)}, Good l → (∀ s ∈ l, s.1 ≤ 1) → ∀ x,
      Real.exp (chain l f₁ x - chain l f x) + Real.exp (chain l f₂ x - chain l f x) ≤ c
  | [], _, _, x => h x
  | s :: l, hl, h1, x => by
    have := (hl s List.mem_cons_self).2
    have hl' : Good l := fun t ht => hl t (List.mem_cons_of_mem _ ht)
    exact lm_pair (hl s List.mem_cons_self).1 (h1 s List.mem_cons_self) ((chain_tame h₁ hl').bdd_shift x)
      ((chain_tame h₂ hl').bdd_shift x) ((chain_tame hf hl').bdd_shift x) fun g =>
        chain_pair hf h₁ h₂ h hl' (fun t ht => h1 t (List.mem_cons_of_mem _ ht)) (x + g)

theorem chain_append (l l' : List (ℝ × Measure F)) (f : F → ℝ) :
    chain (l ++ l') f = chain l (chain l' f) := by
  induction l with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, chain, ih]
end chain
end Projection.Law
#print axioms Projection.Law.lm_tilt
#print axioms Projection.Law.lm_pair
#print axioms Projection.Law.chain_le
#print axioms Projection.Law.chain_pair
