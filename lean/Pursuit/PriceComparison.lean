import Pursuit.PriceResidual
/-! Direct comparison for the inverse price equations. This derivation
uses neither convex duality nor continuity of a variational optimizer. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b q u : Curves ι} {L M : Mat ι} {s : ℝ}

theorem rate_nonneg (x : Pair a q L) (y : Pair b u M) (hs : s ∈ Ioo (0:ℝ) 1) :
    0 ≤ rate (a-b) (q-u) (L-M) s := by
  have hs' := Ioo_subset_Ico_self hs
  obtain ⟨hf,he⟩ := total x y
  obtain ⟨hh,hd⟩ := inv_diff x y hs'
  have hk := running x.pos y.pos (x.upper hs') (y.upper hs') hf hh he
  rw [←hd] at hk
  have eq : s • (a-b) s - head (a-b) s = Bp a L s - Bp b M s - (L-M) := by
    have h : head (a-b) s = head a s - head b s :=
      integral_sub (x.ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
        (y.ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
    rw [h,Bp,Bp,Pi.sub_apply,smul_sub]
    abel
  rw [rate,eq]
  exact div_nonneg hk (sq_nonneg _)

theorem end_le {g f : Curves ι} (hg : Path g) (hf : Path f) (rg : Right g) (rf : Right f)
    (E : Mat ι) (hr : ∀ s ∈ Ioo (0:ℝ) 1, 0 ≤ rate g f E s) :
    trace (g 0 * head f 1) - trace (E * f 0) + trace (E * head f 1) ≤
      trace (head (g*f) 1) := by
  have h : trace (g 0 * head f 1) - trace (E * f 0) ≤ R g f E 1 := by
    apply le_of_tendsto (right_value hg hf rg rf E)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hsub : Ico t 1 ⊆ Ioo (0:ℝ) 1 := fun _ hs => ⟨ht.1.trans_le hs.1,hs.2⟩
    exact image_le_of_deriv_right_le_deriv_boundary
      (continuousOn_const (c := R g f E t))
      (fun x _ => hasDerivWithinAt_const x (Ici x) (R g f E t)) le_rfl
      (curve_cont hg hf E ht.1) (fun _ hs => rate_eq hg hf rg rf E (hsub hs))
      (fun _ hs => hr _ (hsub hs)) (right_mem_Icc.mpr ht.2.le)
  simp only [R,sub_self,mul_zero,trace_zero,zero_sub,div_one] at h
  linarith

theorem weak_end {g f : Curves ι} (hg : Path g) (hf : Path f)
    (hs : ∀ t ∈ Ico (0:ℝ) 1, (g t)ᵀ = g t) :
    trace (head (g*f) 1) = bil g f := by
  let T := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  have hi : Integrable (g*f) uniform := (hg.times hf).int
  refine (T.integral_comp_comm hi).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [inside] with t ht
  change trace ((g*f) t) = _
  rw [Pi.mul_apply,hs t ht]

theorem monotone (x : Pair a q L) (y : Pair b u M) : 0 ≤ bil (a-b) (q-u) := by
  obtain ⟨hf,he⟩ := total x y
  have i := initial x.pos y.pos x.base y.base hf rfl he
  rw [←x.root,←y.root] at i
  have m := end_le (g := a-b) (f := q-u) (x.ha.minus y.ha) (x.hq.minus y.hq)
    (fun _ h => (x.ra _ h).sub (y.ra _ h)) (fun _ h => (x.rq _ h).sub (y.rq _ h))
    (L-M) (fun _ hs => rate_nonneg x y hs)
  exact (i.trans m).trans_eq (weak_end (x.ha.minus y.ha) (x.hq.minus y.hq)
    (fun _ h => by rw [Pi.sub_apply,transpose_sub,x.symm h,y.symm h]))

theorem sign {p : Curves ι} {t α : ℝ} (x : Pair a q L) (y : Pair b u M)
    (ht : 0 < t) (hi : Interpolates t α a b p) : 0 ≤ bil (α • p - b) (q-u) := by
  have eq : a-b = t • (α • p - b) := by
    rw [hi,sub_smul,one_smul,smul_sub]
    abel
  have h := monotone x y
  rw [eq,scale_left] at h
  exact nonneg_of_mul_nonneg_right h ht
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.rate_nonneg
#print axioms Projection.Pressure.Direct.end_le
#print axioms Projection.Pressure.Direct.monotone
#print axioms Projection.Pressure.Direct.sign
#print axioms Projection.Pressure.Direct.weak_end
