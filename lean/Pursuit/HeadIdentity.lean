import Pursuit.TailProduct
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

theorem localInt (hs : 0 ≤ s) (ha : IntegrableOn a (Ioc 0 1)) :
    IntegrableOn a (Ioc s 1) := ha.mono_set (Ioc_subset_Ioc_left hs)

theorem head_identity (hs : s ∈ Icc (0:ℝ) 1) (ha : IntegrableOn a (Ioc 0 1)) :
    IntegrableOn (fun v => head a v + v • a v) (Ioc s 1) ∧
    (∫ v in Ioc s 1, head a v + v • a v) = tail a 0 - s • head a s := by
  have hh := localInt hs.1 ha
  obtain ⟨h₁,h₂,he⟩ := against_one hh
  have h₃ : IntegrableOn (fun v => (v-s) • a v - tail a v) (Ioc s 1) :=
    h₂.integrable.sub h₁
  have h₄ : IntegrableOn (fun v => s • a v) (Ioc s 1) := hh.integrable.smul s
  have h₅ : IntegrableOn (fun v => (v-s) • a v - tail a v + s • a v) (Ioc s 1) :=
    h₃.integrable.add h₄
  have h₆ : IntegrableOn (fun _ : ℝ => tail a 0) (Ioc s 1) := integrable_const _
  have h : (fun v => head a v + v • a v) =ᵐ[volume.restrict (Ioc s 1)]
      (fun v => (v-s) • a v - tail a v + s • a v + tail a 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hv' : v ∈ Icc (0:ℝ) 1 := ⟨hs.1.trans hv.1.le,hv.2⟩
    rw [←split ha hv',head,sub_smul]
    abel
  refine ⟨(h₅.integrable.add h₆).congr h.symm,?_⟩
  rw [integral_congr_ae h,integral_add h₅ h₆,integral_add h₃ h₄,
    integral_sub h₂ h₁,he,sub_self,zero_add,integral_smul,
    setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hs.2),
    sub_smul,one_smul]
  have hx : head a s + tail a s = tail a 0 := split ha hs
  change s • tail a s + _ = _
  rw [←hx,smul_add]
  abel

end Projection.Ordered
#print axioms Projection.Ordered.head_identity
