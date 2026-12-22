import Pursuit.PairRule
import Pursuit.SplitRow
/-! Reconstruct the third edge law using just the two edge marginals
with a common first edge, and ultrametricity. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Ω → ℝ}

def Ultra (x y z : ℝ) : Prop := min x y ≤ z ∧ min x z ≤ y ∧ min y z ≤ x

structure Triangle (μ : Measure Ω) (s u v : Ω → ℝ) : Prop where
  left : PairRule μ uniform s u
  right : PairRule μ uniform s v
  ultrametric : ∀ᵐ w ∂μ, Ultra (s w) (u w) (v w)

variable {F : ℝ → ℝ → ℝ → Mat ι}
def G (F : ℝ → ℝ → ℝ → Mat ι) (z : ℝ × ℝ) :=
  if z.2 ≤ z.1 then F z.1 z.2 z.2 else F z.1 z.2 z.1
def H (F : ℝ → ℝ → ℝ → Mat ι) (z : ℝ × ℝ) :=
  if z.2 ≤ z.1 then 0 else F z.1 z.1 z.2 - F z.1 z.1 z.1

omit [Fintype ι] [DecidableEq ι] in
theorem split_edges {a b c : ℝ} (h : Ultra a b c) :
    F a b c = G F (a,b) + H F (a,c) := by
  rcases h with ⟨h,k,l⟩
  rcases lt_trichotomy b a with hba|hba|hba
  · rw [min_eq_right hba.le] at h
    have e : c = b := le_antisymm (le_of_not_gt fun t => (lt_min hba t).not_ge k) h
    subst c
    simp [G,H,hba.le]
  · subst b
    rw [min_self] at h
    rcases h.eq_or_lt with rfl|t
    · simp [G,H]
    simp [G,H,t.not_ge]
  · rw [min_eq_left hba.le] at h
    have e : c = a := le_antisymm (le_of_not_gt fun t => (lt_min hba t).not_ge l) h
    subst c
    simp [G,H,hba.not_ge]

omit [Fintype ι] [DecidableEq ι] in
theorem choices_eq (a b : ℝ) :
    choices F a b = G F (a,b) + H F (a,b) + F a a a := by
  by_cases h : b ≤ a
  · simp [choices,G,H,h]
  simp [choices,G,H,h]
  abel

theorem reconstruct (d : Triangle μ s u v) (mg : StronglyMeasurable (G F))
    (mh : StronglyMeasurable (H F)) (ig : Integrable (G F) (uniform.prod uniform))
    (ih : Integrable (H F) (uniform.prod uniform))
    (idi : Integrable (fun x => F x x x) uniform) :
    (∫ w, F (s w) (u w) (v w) ∂μ) = triple F := by
  have idg : Integrable (fun x => G F (x,x)) uniform := by simpa [G] using idi
  have idh : Integrable (fun x => H F (x,x)) uniform := by simp [H]
  obtain ⟨ig',eg⟩ := d.left.average mg ig idg
  obtain ⟨ih',eh⟩ := d.right.average mh ih idh
  have im : Integrable (fun x : ℝ × ℝ => F x.1 x.1 x.1) (uniform.prod uniform) :=
    idi.comp_fst uniform
  rw [triple,← smul_right_inj (R:=ℝ) (show (2:ℝ) ≠ 0 by norm_num),
    smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  rw [integral_congr_ae (d.ultrametric.mono fun _ e => split_edges (F:=F) e),
    integral_add ig' ih',smul_add,eg,eh]
  have ikh : Integrable (fun x => G F x + H F x) (uniform.prod uniform) := ig.add ih
  have iall : Integrable (fun x => G F x + H F x + F x.1 x.1 x.1) (uniform.prod uniform) := ikh.add im
  have eq : (∫ x, ∫ y, choices F x y ∂uniform ∂uniform) =
      ∫ z, (G F z + H F z) + F z.1 z.1 z.1 ∂uniform.prod uniform := by
    rw [integral_prod _ iall]
    simp_rw [choices_eq]
  rw [eq,integral_add ikh im,integral_add ig ih,integral_prod _ im]
  simp only [G,H,le_refl,if_true,integral_const,probReal_univ,one_smul]
  abel

end Projection.Clock
#print axioms Projection.Clock.split_edges
#print axioms Projection.Clock.choices_eq
#print axioms Projection.Clock.reconstruct
