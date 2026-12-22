import Pursuit.RecoverScore
import Pursuit.PriceCertificate
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : ℝ → Mat ι} {z : ℝ → ℝ} {s t : ℝ}

def defect (a q : ℝ → Mat ι) (s : ℝ) :=
  a s * (1-tail q s) - head (pair a q) s - B a q s * q s

theorem defect_eq (hs : s ∈ Icc (0:ℝ) 1)
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) :
    defect a q s = response a q s - q s := by
  rw [response_formula hs ha hq hp,defect]
  abel

theorem tails_flat (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : s ≤ t)
    (ha : IntegrableOn a (Ioc 0 1)) (hf : ∀ v ∈ Ioc s t, a v = a s) :
    tail a s = (t-s) • a s + tail a t := by
  have he : (∫ v in Ioc s t, a v) = ∫ _ in Ioc s t, a s :=
    setIntegral_congr_fun measurableSet_Ioc hf
  rw [← split (localInt hs.1 ha) ⟨hst,ht.2.le⟩,he,setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hst)]

theorem defect_flat (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (hst : s ≤ t)
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1))
    (hf : ∀ v ∈ Icc s t, a v = a s ∧ q v = q s) :
    defect a q s = defect a q t := by
  have fa := tails_flat hs ht hst ha (fun v hv => (hf v (Ioc_subset_Icc_self hv)).1)
  have fq := tails_flat hs ht hst hq (fun v hv => (hf v (Ioc_subset_Icc_self hv)).2)
  have fp := tails_flat hs ht hst hp (fun v hv => by
    obtain ⟨ha',hq'⟩ := hf v (Ioc_subset_Icc_self hv)
    rw [pair,pair,ha',hq'])
  obtain ⟨ea,eq⟩ := hf t ⟨hst,le_rfl⟩
  have eb : B a q s = B a q t := by
    rw [B,B,ea,fa,sub_smul]
    abel
  have eh : head (pair a q) t = head (pair a q) s + (t-s) • pair a q s := by
    have e := split hp (Ico_subset_Icc_self hs)
    have e' := split hp (Ico_subset_Icc_self ht)
    change head _ _ + _ = _ at e e'
    rw [fp,← add_assoc] at e
    exact add_right_cancel (e'.trans e.symm)
  rw [defect,defect,ea,eq,eb,eh,fq,pair,Matrix.mul_sub,Matrix.mul_sub,
    Matrix.mul_add,Matrix.mul_smul]
  abel

def Flat (z : ℝ → ℝ) (a q : ℝ → Mat ι) : Prop :=
  ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, z s = z t → a s = a t ∧ q s = q t

theorem Flat.error (h : Flat z a q) (hz : Score z)
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1))
    (hs : s ∈ Ico (0:ℝ) 1) (ht : t ∈ Ico (0:ℝ) 1) (he : z s = z t) :
    defect a q s = defect a q t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this ht hs he.symm (le_of_not_ge hst)).symm
  apply defect_flat hs ht hst ha hq hp
  intro v hv
  have hv' : v ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hv.1,hv.2.trans_lt ht.2⟩
  exact h v hv' s hs (le_antisymm ((hz.mono hv' ht hv.2).trans_eq he.symm) (hz.mono hs hv' hv.1))

end Projection.Ordered
#print axioms Projection.Ordered.defect_flat
#print axioms Projection.Ordered.Flat.error
