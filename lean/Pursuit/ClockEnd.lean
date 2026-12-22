import Pursuit.Grid
/-! The left limit at one follows from the trace of any bounded
Loewner-increasing path. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℝ → Mat ι}

theorem Path.limit (h : Path q) (m : MonotoneOn q (Ico 0 1)) :
    ∃ x, Tendsto q (𝓝[<] 1) (𝓝 x) := by
  apply CompleteSpace.complete (f:=Filter.map q (𝓝[<] 1))
  apply Metric.cauchy_iff.mpr
  refine ⟨inferInstance,fun ε he => ?_⟩
  let S := (fun t => (q t).trace) '' Ico (0:ℝ) 1
  have ne : S.Nonempty := ⟨_,0,⟨le_rfl,zero_lt_one⟩,rfl⟩
  have b : BddAbove S := by
    obtain ⟨C,_,hb⟩ := h.bound
    let L := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
    refine ⟨‖L‖*C,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact le_trans (le_abs_self _) (le_trans (by simpa only [Real.norm_eq_abs] using! L.le_opNorm (q t))
      (mul_le_mul_of_nonneg_left (hb t (Ico_subset_Icc_self ht)) (norm_nonneg L)))
  obtain ⟨_,⟨a,ha,rfl⟩,hp⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) he)
  refine ⟨_,image_mem_map (Ico_mem_nhdsLT ha.2),?_⟩
  have dist_lt (x y : ℝ) (hx : x ∈ Ico a 1) (hy : y ∈ Ico a 1)
      (hxy : x ≤ y) : dist (q x) (q y) < ε := by
    have h₁ : x ∈ Ico (0:ℝ) 1 := ⟨ha.1.trans hx.1,hx.2⟩
    have h₂ : y ∈ Ico (0:ℝ) 1 := ⟨ha.1.trans hy.1,hy.2⟩
    have d := Pressure.norm_trace (sub_nonneg.mpr (m h₁ h₂ hxy))
    rw [trace_sub] at d
    have i := trace_inc (m ha h₁ hx.1)
    have j : (q y).trace ≤ sSup S := le_csSup b ⟨y,h₂,rfl⟩
    rw [dist_comm,dist_eq_norm_sub]
    linarith
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rcases le_total x y with t|t
  · exact dist_lt x y hx hy t
  rw [dist_comm]
  exact dist_lt y x hy hx t

end Projection.Ordered
#print axioms Projection.Ordered.Path.limit
