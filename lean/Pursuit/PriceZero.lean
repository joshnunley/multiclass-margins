import Pursuit.PriceComparison
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem sq_zero {L M H : Mat ι} (hl : L.PosDef) (hm : M.PosDef) (hh : Hᵀ = H)
    (hz : trace (L * H * M * H) ≤ 0) : H = 0 := by
  have l := nonneg_iff_posSemidef.mpr hl.posSemidef
  have m := nonneg_iff_posSemidef.mpr hm.posSemidef
  have il := (CFC.isUnit_sqrt_iff L l).mpr hl.isUnit
  have im := (CFC.isUnit_sqrt_iff M m).mpr hm.isUnit
  let X := CFC.sqrt M * H * CFC.sqrt L
  have e : trace (Xᴴ * X) = trace (L * H * M * H) := by
    have h : Hᴴ = H := by simpa using hh
    rw [show X = CFC.sqrt M * H * CFC.sqrt L from rfl,
      conjTranspose_mul,conjTranspose_mul,h,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq,
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg L)).isHermitian.eq]
    simp only [←Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ (CFC.sqrt M) (CFC.sqrt M),CFC.sqrt_mul_sqrt_self M m,
      trace_mul_cycle]
    simp only [←Matrix.mul_assoc,CFC.sqrt_mul_sqrt_self L l]
  have p := posSemidef_conjTranspose_mul_self X
  have ex := conjTranspose_mul_self_eq_zero.mp
    (p.trace_eq_zero_iff.mp (le_antisymm (e.le.trans hz) p.trace_nonneg))
  apply im.mul_left_cancel
  apply il.mul_right_cancel
  rw [mul_zero,zero_mul]
  exact ex

theorem rate_zero {g f : Curves ι} (hg : Path g) (hf : Path f) (rg : Right g) (rf : Right f)
    (E : Mat ι) (hr : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ rate g f E s)
    (hz : R g f E 1 ≤ trace (g 0 * head f 1) - trace (E * f 0)) :
    ∀ s ∈ Ioo (0:ℝ) 1, rate g f E s = 0 := by
  have hm {v t : ℝ} (hv : 0 < v) (ht : t ∈ Icc v 1) : R g f E v ≤ R g f E t := by
    have hsub : Ico v 1 ⊆ Ioo (0:ℝ) 1 := fun _ hs => ⟨hv.trans_le hs.1,hs.2⟩
    exact image_le_of_deriv_right_le_deriv_boundary
      (continuousOn_const (c := R g f E v))
      (fun x _ => hasDerivWithinAt_const x (Ici x) (R g f E v)) le_rfl
      (curve_cont hg hf E hv) (fun _ hs => rate_eq hg hf rg rf E (hsub hs))
      (fun _ hs => hr _ (hsub hs)) ht
  have hc (t) (ht : t ∈ Ioo (0:ℝ) 1) : R g f E t = R g f E 1 := by
    refine le_antisymm (hm ht.1 (right_mem_Icc.mpr ht.2.le)) (hz.trans ?_)
    apply le_of_tendsto (right_value hg hf rg rf E)
    filter_upwards [Ioo_mem_nhdsGT ht.1] with v hv
    exact hm hv.1 ⟨hv.2.le,ht.2.le⟩
  intro s hs
  have he : HasDerivWithinAt (R g f E) 0 (Ici s) s := by
    refine (hasDerivWithinAt_const s (Ici s) (R g f E 1)).congr_of_eventuallyEq ?_ (hc s hs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hs.1 hs.2)] with t ht
    exact hc t ht
  exact (uniqueDiffWithinAt_Ici s).eq_deriv _ (rate_eq hg hf rg rf E hs) he
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.sq_zero
#print axioms Projection.Pressure.Direct.rate_zero
