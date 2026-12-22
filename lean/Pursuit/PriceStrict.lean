import Pursuit.PriceInjective
/-! Equality in the direct comparison identifies both response paths on
the half-open interval. No strict order on the matrix directions is assumed. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a b q u : Curves ι} {L M : Mat ι} {s : ℝ}

theorem residual_zero (x : Pair a q L) (y : Pair b u L) (hs : s ∈ Ioo (0:ℝ) 1)
    (hz : rate (a-b) (q-u) (L-L) s = 0) : H (q-u) s = 0 := by
  have hs' := Ioo_subset_Ico_self hs
  obtain ⟨hh,h⟩ := inv_diff x y hs'
  have hm : (Bp b L s).PosDef :=
    (pd_of_product (y.inv.2.2 s hs').2
      (nonneg_iff_posSemidef.mpr (y.inv.2.2 s hs').1.posSemidef)).2
  have hl : (Bp a L s).PosDef :=
    (pd_of_product (x.inv.2.2 s hs').2
      (nonneg_iff_posSemidef.mpr (x.inv.2.2 s hs').1.posSemidef)).2
  have eq : s • (a-b) s - head (a-b) s = Bp a L s - Bp b L s := by
    have e : head (a-b) s = head a s - head b s :=
      integral_sub (x.ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
        (y.ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
    rw [e,Bp,Bp,Pi.sub_apply,smul_sub]
    abel
  rw [rate,eq,h,sub_self,zero_mul,trace_zero,sub_zero,div_eq_zero_iff] at hz
  exact sq_zero hl hm hh (hz.resolve_right (pow_ne_zero _ hs.1.ne')).le

theorem strict (x : Pair a q L) (y : Pair b u M) (hz : bil (a-b) (q-u) ≤ 0) :
    ∀ s ∈ Ico (0:ℝ) 1, q s = u s := by
  obtain ⟨hf,he⟩ := total x y
  have i := root_estimate x.pos y.pos x.base y.base hf rfl he
  rw [←x.root,←y.root] at i
  have hg : Path (a-b) := x.ha.minus y.ha
  have hu : Path (q-u) := x.hq.minus y.hq
  have rg : Right (a-b) := fun _ h => (x.ra _ h).sub (y.ra _ h)
  have rf : Right (q-u) := fun _ h => (x.rq _ h).sub (y.rq _ h)
  rw [←weak_end hg hu (fun _ h => by rw [Pi.sub_apply,transpose_sub,x.symm h,y.symm h])] at hz
  have k := end_le hg hu rg rf (L-M) (fun _ hs => rate_nonneg x y hs)
  simp only [Pi.sub_apply] at k
  have hF : head (q-u) 1 = 0 := by
    apply sq_zero x.inv.1 y.inv.1 hf
    rw [←he]
    linarith
  rw [hF,mul_zero,zero_mul,sub_eq_zero] at he
  subst M
  have hr : R (a-b) (q-u) (L-L) 1 ≤ trace ((a-b) 0 * head (q-u) 1) -
      trace ((L-L)*(q-u) 0) := by
    simpa [R,hF] using hz
  have ht := rate_zero hg hu rg rf (L-L) (fun _ hs => rate_nonneg x y hs) hr
  intro s hs
  exact sub_eq_zero.mp (injective hu rf hF (fun _ h => residual_zero x y h (ht _ h)) s hs)
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.residual_zero
#print axioms Projection.Pressure.Direct.strict
