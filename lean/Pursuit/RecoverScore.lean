import Pursuit.Response
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
/-! Right-continuous scores and their observable plateaus. -/
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Observation
abbrev uniform := volume.restrict (Ioc (0:ℝ) 1)
theorem inside : ∀ᵐ t ∂uniform, t ∈ Ico (0:ℝ) 1 := by
  rw [uniform,ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by simp [ae_iff]] with x hx
  exact fun h => ⟨h.1.le,h.2.lt_of_ne hx⟩

def upper (z : ℝ → ℝ) (y : ℝ) := {1} ∪ {t | t ∈ Ico (0:ℝ) 1 ∧ y ≤ z t}
def index (z : ℝ → ℝ) (y : ℝ) := sInf (upper z y)
theorem upper_nonempty (z y) : (upper z y).Nonempty := ⟨1,Or.inl rfl⟩
theorem upper_lower (z y) : 0 ∈ lowerBounds (upper z y) := by
  rintro a (h|h)
  · rw [Set.mem_singleton_iff] at h
    exact h ▸ zero_le_one
  exact h.1.1

theorem increasing (z) : Monotone (index z) := by
  intro a b hab
  apply csInf_le_csInf ⟨0,upper_lower z a⟩ (upper_nonempty z b)
  rintro t (h|h)
  · exact Or.inl h
  exact Or.inr ⟨h.1,hab.trans h.2⟩

structure Score (z : ℝ → ℝ) : Prop where
  meas : Measurable z
  mono : MonotoneOn z (Ico 0 1)
  right : ∀ s ∈ Ico (0:ℝ) 1, ContinuousWithinAt z (Ioi s) s

variable {z e : ℝ → ℝ}
theorem Score.recover (h : Score z) {s} (hs : s ∈ Ico (0:ℝ) 1) :
    index z (z s) ∈ Ico (0:ℝ) 1 ∧ z (index z (z s)) = z s := by
  let v := index z (z s)
  have hv : v ≤ s := csInf_le ⟨0,upper_lower _ _⟩ (Or.inr ⟨hs,le_rfl⟩)
  have h0 : 0 ≤ v := le_csInf (upper_nonempty _ _) (upper_lower _ _)
  have h1 : v < 1 := hv.trans_lt hs.2
  refine ⟨⟨h0,h1⟩,le_antisymm (h.mono ⟨h0,h1⟩ hs hv) ?_⟩
  by_contra! he
  obtain ⟨u,hu,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h.right v ⟨h0,h1⟩).tendsto (gt_mem_nhds he))
  obtain ⟨t,ht,ht'⟩ := exists_lt_of_csInf_lt (upper_nonempty z (z s)) (lt_min h1 hu)
  have hv' : v ≤ t := csInf_le ⟨0,upper_lower _ _⟩ ht
  rcases ht with ht|ht
  · exact (lt_min_iff.mp ht').1.ne ht
  obtain rfl|hvt := hv'.eq_or_lt
  · exact he.not_ge ht.2
  · exact (not_lt.mpr ht.2) (hh ⟨hvt,(lt_min_iff.mp ht').2⟩)

theorem Score.factor {Y : Type} [MeasurableSpace Y] {P : ℝ → Y}
    (h : Score z) (hm : Measurable P)
    (he : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, z s = z t → P s = P t) :
    Measurable (P ∘ index z) ∧ P =ᵐ[uniform] (P ∘ index z) ∘ z := by
  refine ⟨hm.comp (increasing z).measurable,?_⟩
  filter_upwards [inside] with s hs
  obtain ⟨ht,hz⟩ := h.recover hs
  exact he _ hs _ ht hz.symm

theorem Score.test {C : ℝ} (h : Score z) (hm : Measurable e)
    (he : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, z s = z t → e s = e t)
    (hc : 0 < C) (hb : ∀ᵐ s ∂uniform, ‖e s‖ ≤ C)
    (hg : ∀ g : ℝ →ᵇ ℝ, (∫ s, e s * g (z s) ∂uniform) = 0) :
    e =ᵐ[uniform] 0 := by
  obtain ⟨hp,hf⟩ := h.factor hm he
  have hi := (integrable_const C).mono' hm.aestronglyMeasurable hb
  have hi' := (integrable_map_measure hp.aestronglyMeasurable
    h.meas.aemeasurable).mpr (hi.congr hf)
  have ho := Replica.orthogonal h.meas hi' hi hc hb hg
  have hq : (∫ s, e s * e s ∂uniform) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) ho
    filter_upwards [hf] with s hs
    exact congrArg (e s * ·) hs
  have hx := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun s => mul_self_nonneg (e s))
    (hi.mul_bdd hm.aestronglyMeasurable hb)).mp hq
  exact hx.mono fun _ hs => mul_self_eq_zero.mp hs
end Projection.Observation
#print axioms Projection.Observation.Score.recover
#print axioms Projection.Observation.Score.factor
#print axioms Projection.Observation.Score.test
