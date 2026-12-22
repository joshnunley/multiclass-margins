import Pursuit.RecoverScore
import Mathlib.MeasureTheory.Integral.Prod
/-! One row of a sampled step tree. The seed A includes the mark and
all shared information. B is resampled twice, even on the same leaf. -/
open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Replica
open Projection.Observation

instance uniformProb : IsProbabilityMeasure uniform := by
  rw [isProbabilityMeasure_iff,uniform,Measure.restrict_apply_univ,Real.volume_Ioc]
  simp

structure Split (L : ℝ) where
  A : Type
  B : Type
  [msA : MeasurableSpace A]
  [msB : MeasurableSpace B]
  μ : Measure A
  ν : Measure B
  [pa : IsProbabilityMeasure μ]
  [pb : IsProbabilityMeasure ν]
  g : (ℝ × A) × B → ℝ
  h : (ℝ × A) × B → ℝ
  mg : Measurable g
  mh : Measurable h
  bg : ∀ z, ‖g z‖ ≤ L
  bh : ∀ z, ‖h z‖ ≤ L

attribute [instance] Split.msA Split.msB Split.pa Split.pb

namespace Split
variable {L : ℝ} (d : Split L)
abbrev U := d.A × d.B × d.B
abbrev seed := d.μ.prod (d.ν.prod d.ν)

def draw (s : ℝ) (w : d.U) := d.g ((s,w.1),w.2.1) * d.h ((s,w.1),w.2.2)
def p (s : ℝ) :=
  ∫ x, (∫ y, d.g ((s,x),y) ∂d.ν) * (∫ y, d.h ((s,x),y) ∂d.ν) ∂d.μ

theorem meas : Measurable (Function.uncurry d.draw) :=
  (d.mg.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.fst)).mul
    (d.mh.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd.snd))

theorem bound (s : ℝ) (w : d.U) : ‖d.draw s w‖ ≤ L*L := by
  rw [draw,norm_mul]
  exact mul_le_mul (d.bg _) (d.bh _) (norm_nonneg _) ((norm_nonneg _).trans (d.bg ((s,w.1),w.2.1)))

theorem pair (s : ℝ) : (∫ w, d.draw s w ∂d.seed) = d.p s := by
  have hi : Integrable (d.draw s) d.seed := Integrable.of_bound
    (d.meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
    (Eventually.of_forall (d.bound s))
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_prod_mul (fun y => d.g ((s,x),y)) (fun y => d.h ((s,x),y))

theorem p_meas : Measurable d.p := by
  rw [show d.p = fun s => ∫ w, d.draw s w ∂d.seed from funext fun s => (d.pair s).symm]
  exact d.meas.stronglyMeasurable.integral_prod_right'.measurable

theorem p_bound (s) : ‖d.p s‖ ≤ L*L := by
  rw [←d.pair]
  simpa using norm_integral_le_of_norm_le_const (μ:=d.seed) (Eventually.of_forall (d.bound s))

abbrev oneLaw := uniform.prod d.seed
abbrev twoLaw := uniform.prod (d.seed.prod d.seed)
def one (z : ℝ → ℝ) (f : ℝ →ᵇ ℝ) (w : ℝ × d.U) :=
  d.draw w.1 w.2 * f (z w.1)
def two (w : ℝ × d.U × d.U) := d.draw w.1 w.2.1 * d.draw w.1 w.2.2

theorem meas_one {z : ℝ → ℝ} (hz : Measurable z) (f : ℝ →ᵇ ℝ) : Measurable (d.one z f) :=
  d.meas.mul (f.continuous.measurable.comp (hz.comp measurable_fst))

theorem meas_two : Measurable d.two :=
  (d.meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul
    (d.meas.comp (measurable_fst.prodMk measurable_snd.snd))

theorem one_mean {z : ℝ → ℝ} (hz : Measurable z) (f : ℝ →ᵇ ℝ) :
    (∫ w, d.one z f w ∂d.oneLaw) = ∫ s, d.p s * f (z s) ∂uniform := by
  have hi : Integrable (d.one z f) d.oneLaw := by
    refine Integrable.of_bound (d.meas_one hz f).aestronglyMeasurable (L*L*‖f‖) ?_
    filter_upwards with w
    rw [one,norm_mul]
    exact mul_le_mul (d.bound _ _) (f.norm_coe_le_norm _) (norm_nonneg _) (mul_self_nonneg _)
  rw [integral_prod _ hi]
  simp only [one,integral_mul_const,d.pair]

theorem two_mean :
    (∫ w, d.two w ∂d.twoLaw) = ∫ s, d.p s * d.p s ∂uniform := by
  have hi : Integrable d.two d.twoLaw := by
    refine Integrable.of_bound d.meas_two.aestronglyMeasurable (L*L*(L*L)) ?_
    filter_upwards with w
    rw [two,norm_mul]
    exact mul_le_mul (d.bound _ _) (d.bound _ _) (norm_nonneg _) (mul_self_nonneg _)
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with s
  rw [← d.pair]
  exact integral_prod_mul (d.draw s) (d.draw s)

end Split
end Projection.Replica
#print axioms Projection.Replica.Split.pair
#print axioms Projection.Replica.Split.p_bound
#print axioms Projection.Replica.Split.one_mean
#print axioms Projection.Replica.Split.two_mean
