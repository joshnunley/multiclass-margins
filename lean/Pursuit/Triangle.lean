import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type) := Matrix ι ι ℝ
variable {a q : ℝ → Mat ι} {s : ℝ}

def tail (a : ℝ → Mat ι) (s : ℝ) := ∫ t in Ioc s 1, a t
def head (a : ℝ → Mat ι) (s : ℝ) := ∫ t in Ioc 0 s, a t
def pair (a q : ℝ → Mat ι) (t : ℝ) := a t*q t

theorem triangle (ha : IntegrableOn a (Ioc s 1)) (hq : IntegrableOn q (Ioc s 1)) :
    IntegrableOn (fun v => tail a v*q v) (Ioc s 1) ∧
    IntegrableOn (fun v => a v*(∫ y in Ioc s v, q y)) (Ioc s 1) ∧
    (∫ v in Ioc s 1, tail a v*q v) =
      ∫ v in Ioc s 1, a v*(∫ y in Ioc s v, q y) := by
  let μ := volume.restrict (Ioc s (1:ℝ))
  let f := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => a p.1*q p.2)
  have hf : Integrable f (μ.prod μ) :=
    (Integrable.mul_prod ha hq).indicator (measurableSet_le measurable_snd measurable_fst)
  have hr : (fun y => ∫ x, f (x,y) ∂μ) =ᵐ[μ] fun y => tail a y*q y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change (∫ x in Ioc s 1, (Ici y).indicator (fun x => a x*q y) x) = _
    have he : Ici y ∩ Ioc s 1 = Icc y 1 := by
      ext t
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hy.1.trans_le h.1,h.2⟩⟩
    rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,
      he,integral_Icc_eq_integral_Ioc,integral_mul_const_of_integrable]
    · rfl
    exact ha.mono_set (Ioc_subset_Ioc_left hy.1.le)
  have hl : (fun x => ∫ y, f (x,y) ∂μ) =ᵐ[μ] fun x => a x*(∫ y in Ioc s x, q y) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    change (∫ y in Ioc s 1, (Iic x).indicator (fun y => a x*q y) y) = _
    rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,
      inter_comm,Ioc_inter_Iic,inf_eq_right.mpr hx.2,integral_const_mul_of_integrable]
    exact hq.mono_set (Ioc_subset_Ioc_right hx.2)
  refine ⟨hf.integral_prod_right.congr hr,hf.integral_prod_left.congr hl,?_⟩
  exact (integral_congr_ae hr).symm.trans
    ((integral_prod_symm f hf).symm.trans ((integral_prod f hf).trans (integral_congr_ae hl)))

end Projection.Ordered
#print axioms Projection.Ordered.triangle
