import Pursuit.PriceOrder
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ} {a₁ q₁ : Mat ι}

theorem tail_limit (ha : IntegrableOn a (Ioc 0 1)) :
    Tendsto (tail a) (𝓝[<] 1) (𝓝 0) := by
  have h : IntegrableOn a (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (f := a) (a := (0:ℝ)) (by finiteness)).mpr ha
  have ht := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le zero_le_one] at ht
  have hc : ContinuousOn (head a) (Icc 0 1) :=
    ht.congr (fun _ hv => (intervalIntegral.integral_of_le hv.1).symm)
  have he : Tendsto (head a) (𝓝[<] 1) (𝓝 (head a 1)) :=
    (hc 1 (right_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
      (mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self)
  have hr := (tendsto_const_nhds (x := head a 1)).sub he
  rw [sub_self] at hr
  refine hr.congr' ?_
  filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
  exact (eq_sub_of_add_eq' (split ha (Ico_subset_Icc_self ht))).symm

theorem price_path (ha : IntegrableOn a (Ioc 0 1)) (hs : s ∈ Ico (0:ℝ) 1) (q : ℝ → Mat ι) :
    B a q s = B a q 0 + s • a s - head a s := by
  have he := split ha (Ico_subset_Icc_self hs)
  rw [B,B,zero_smul,add_zero,←he,head]
  abel

theorem endpoint (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hb : ∀ t ∈ Ico (0:ℝ) 1, q t ≤ 1)
    (h : ∀ t ∈ Ico (0:ℝ) 1, B a q t * C q t = 1) :
    (1-q₁).PosDef ∧ D a q + a₁ = (1-q₁)⁻¹ := by
  let _ : OrderClosedTopology (Mat ι) := cone_closed
  have hi : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hB := ((tendsto_const_nhds (x := D a q)).add (tail_limit ha)).add (hi.smul ha₁)
  have hC := ((tendsto_const_nhds (x := (1:Mat ι))).sub (tail_limit hq)).sub (hi.smul hq₁)
  rw [add_zero,one_smul] at hB
  rw [sub_zero,one_smul] at hC
  have he : (D a q + a₁)*(1-q₁) = 1 := by
    refine tendsto_nhds_unique_of_eventuallyEq (hB.mul hC) tendsto_const_nhds ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact h t ht
  have hs : q₁ ≤ 1 := le_of_tendsto hq₁
    (eventually_of_mem (Ico_mem_nhdsLT zero_lt_one) hb)
  exact ⟨(pd_of_product he (sub_nonneg.mpr hs)).1,(Matrix.inv_eq_left_inv he).symm⟩

end Projection.Ordered
#print axioms Projection.Ordered.endpoint
