import Pursuit.Plateau
/-! Bounded measurable matrix path calculus in operator norm. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : ℝ → Mat ι}

structure Path (a : ℝ → Mat ι) : Prop where
  meas : StronglyMeasurable a
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0:ℝ) 1, ‖a s‖ ≤ C

namespace Path
variable (ha : Path a) (hq : Path q)

theorem const (u : Mat ι) : Path (fun _ => u) :=
  ⟨stronglyMeasurable_const,‖u‖,norm_nonneg _,fun _ _ => le_rfl⟩

theorem plus (ha : Path a) (hq : Path q) : Path (fun s => a s + q s) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  obtain ⟨D,hD,hd⟩ := hq.bound
  exact ⟨ha.meas.add hq.meas,C+D,add_nonneg hC hD,fun s hs =>
    (norm_add_le _ _).trans (add_le_add (hc s hs) (hd s hs))⟩

theorem minus (ha : Path a) (hq : Path q) : Path (fun s => a s - q s) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  obtain ⟨D,hD,hd⟩ := hq.bound
  exact ⟨ha.meas.sub hq.meas,C+D,add_nonneg hC hD,fun s hs =>
    (norm_sub_le _ _).trans (add_le_add (hc s hs) (hd s hs))⟩

theorem times (ha : Path a) (hq : Path q) : Path (fun s => a s * q s) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  obtain ⟨D,hD,hd⟩ := hq.bound
  exact ⟨ha.meas.mul hq.meas,C*D,mul_nonneg hC hD,fun s hs =>
    (norm_mul_le _ _).trans (mul_le_mul (hc s hs) (hd s hs) (norm_nonneg _) hC)⟩

theorem scale (ha : Path a) : Path (fun s => s • a s) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  refine ⟨stronglyMeasurable_id.smul ha.meas,C,hC,fun s hs => ?_⟩
  rw [norm_smul,Real.norm_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (hc s hs)

theorem int (ha : Path a) : IntegrableOn a (Ioc 0 1) := by
  obtain ⟨C,_,hc⟩ := ha.bound
  exact (integrable_const C).mono' ha.meas.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hc t (Ioc_subset_Icc_self ht))

theorem segment (ha : Path a) {v w : ℝ → ℝ} (hv : Measurable v) (hw : Measurable w)
    (h : ∀ s ∈ Icc (0:ℝ) 1, 0 ≤ v s ∧ w s ≤ 1) :
    Path (fun s => ∫ t in Ioc (v s) (w s), a t) := by
  obtain ⟨C,hC,hc⟩ := ha.bound
  let f := {z : ℝ × ℝ | v z.1 < z.2 ∧ z.2 ≤ w z.1}.indicator (fun z => a z.2)
  have hf : StronglyMeasurable f :=
    (ha.meas.comp_measurable measurable_snd).indicator
      ((measurableSet_lt (hv.comp measurable_fst) measurable_snd).inter
        (measurableSet_le measurable_snd (hw.comp measurable_fst)))
  have he : (fun s => ∫ t in Ioc (v s) (w s), a t) = fun s => ∫ t, f (s,t) := by
    funext s
    exact (integral_indicator (μ:=volume) (s:=Ioc (v s) (w s)) (f:=a) measurableSet_Ioc).symm
  refine ⟨he.symm ▸ hf.integral_prod_right',C,hC,fun s hs => ?_⟩
  have ht : ∀ᵐ t ∂volume.restrict (Ioc (v s) (w s)), ‖a t‖ ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      hc t ⟨(h s hs).1.trans ht.1.le,ht.2.trans (h s hs).2⟩
  refine (norm_integral_le_of_norm_le_const ht).trans (mul_le_of_le_one_right hC ?_)
  rw [Measure.real,Measure.restrict_apply_univ,← Measure.real,Real.volume_real_Ioc]
  exact max_le (sub_le_self _ (h s hs).1 |>.trans (h s hs).2) zero_le_one

theorem pre (ha : Path a) : Path (head a) :=
  ha.segment measurable_const measurable_id (fun _ h => ⟨le_rfl,h.2⟩)

theorem post (ha : Path a) : Path (tail a) :=
  ha.segment measurable_id measurable_const (fun _ h => ⟨h.1,le_rfl⟩)

theorem error (ha : Path a) (hq : Path q) : Path (defect a q) :=
  ((ha.times ((const 1).minus hq.post)).minus (ha.times hq).pre).minus
    ((((const (D a q)).plus ha.post).plus ha.scale).times hq)
end Path
end Projection.Ordered
#print axioms Projection.Ordered.Path.int
#print axioms Projection.Ordered.Path.segment
#print axioms Projection.Ordered.Path.error
