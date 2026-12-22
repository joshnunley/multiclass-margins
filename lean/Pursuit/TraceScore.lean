import Pursuit.PathBound
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : ℝ → Mat ι} {ρ z : ℝ → ℝ}

def score (q : ℝ → Mat ι) (ρ : ℝ → ℝ) (s : ℝ) := (q s).trace + ρ s

omit [DecidableEq ι] in
theorem trace_inc {u v : Mat ι} (h : u ≤ v) : u.trace ≤ v.trace := by
  have h' := (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg
  rwa [trace_sub,sub_nonneg] at h'

omit [DecidableEq ι] in
theorem trace_unique {u v : Mat ι} (h : u ≤ v) (he : u.trace = v.trace) : u = v := by
  have h' := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  exact (sub_eq_zero.mp (h'.trace_eq_zero_iff.mp (by rw [trace_sub,he,sub_self]))).symm

theorem score_ok (hq : Path q) (hm : MonotoneOn q (Ico 0 1)) (hr : Right q)
    (hρ : Score ρ) : Score (score q ρ) := by
  have hc : Continuous (fun x : Mat ι => x.trace) :=
    (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional
  exact ⟨(hc.comp_stronglyMeasurable hq.meas).measurable.add hρ.meas,
    fun _ hs _ ht h => add_le_add (trace_inc (hm hs ht h)) (hρ.mono hs ht h),
    fun s hs => ((hc.tendsto _).comp (hr s hs).tendsto).add (hρ.right s hs).tendsto⟩

omit [DecidableEq ι] in
theorem score_separates (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    {s t} (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1)
    (he : score q ρ s = score q ρ t) : q s = q t ∧ ρ s = ρ t := by
  wlog hst : s ≤ t generalizing s t
  · obtain ⟨h,k⟩ := this ht hs he.symm (le_of_not_ge hst)
    exact ⟨h.symm,k.symm⟩
  have h := hm hs ht hst
  have h' := trace_inc h
  have k := hρ.mono hs ht hst
  unfold score at he
  exact ⟨trace_unique h (by linarith),by linarith⟩

omit [DecidableEq ι] in
theorem flat_of_response (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    (hf : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, q s = q t → ρ s = ρ t → a s = a t) :
    Flat (score q ρ) a q := by
  intro s hs t ht h
  obtain ⟨e,e'⟩ := score_separates hm hρ hs ht h
  exact ⟨hf s hs t ht e e',e⟩

theorem observable_equation (ha : Path a) (hq : Path q) (hz : Score z)
    (hf : Flat z a q)
    (ht : ∀ g : ℝ →ᵇ ℝ, (∫ s, g (z s) • defect a q s ∂uniform) = 0) :
    ∀ᵐ t ∂uniform, q t = response a q t := by
  have hd := ha.error hq
  obtain ⟨C,hC,hb⟩ := hd.bound
  have hz' (i j : ι) : ∀ᵐ t ∂uniform, defect a q t i j = 0 := by
    let L := (Matrix.entryLinearMap ℝ ℝ (m:=ι) (n:=ι) i j).toContinuousLinearMap
    refine hz.test (e:=fun t => L (defect a q t))
      (L.continuous.comp_stronglyMeasurable hd.meas).measurable
      (fun _ hs _ ht h => congrArg L (hf.error hz ha.int hq.int (ha.times hq).int hs ht h))
      (C:=‖L‖ * C + 1) (by positivity) ?_ ?_
    · filter_upwards [inside] with s hs
      exact ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s (Ico_subset_Icc_self hs))
        (norm_nonneg _))).trans (le_add_of_nonneg_right zero_le_one)
    · intro g
      have hi : Integrable (fun s => g (z s) • defect a q s) uniform := by
        apply (integrable_const (‖g‖ * C)).mono'
          (((g.continuous.measurable.comp hz.meas).stronglyMeasurable.smul hd.meas).aestronglyMeasurable)
        filter_upwards [inside] with s hs
        change ‖g (z s) • defect a q s‖ ≤ _
        rw [norm_smul]
        exact mul_le_mul (g.norm_coe_le_norm _) (hb s (Ico_subset_Icc_self hs))
          (norm_nonneg _) (norm_nonneg _)
      have e := L.integral_comp_comm hi
      rw [ht g,map_zero] at e
      simpa only [map_smul,smul_eq_mul,mul_comm] using e
  filter_upwards [inside,ae_all_iff.mpr (fun i => ae_all_iff.mpr (hz' i))] with t ht he
  have h : defect a q t = 0 := Matrix.ext fun i j => he i j
  rw [defect_eq (Ico_subset_Icc_self ht) ha.int hq.int (ha.times hq).int] at h
  exact (sub_eq_zero.mp h).symm
end Projection.Ordered
#print axioms Projection.Ordered.score_ok
#print axioms Projection.Ordered.score_separates
#print axioms Projection.Ordered.observable_equation
