import Pursuit.PriceCurve
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Pair (a q : Curves ι) (L : Mat ι) : Prop where
  ha : Path a
  hq : Path q
  ra : Right a
  rq : Right q
  mono : MonotoneOn a (Ico 0 1)
  base : 0 ≤ q 0
  inv : Price a q L

def Bp (a : Curves ι) (L : Mat ι) (s : ℝ) := L + s • a s - head a s

variable {a b q u : Curves ι} {L M : Mat ι} {s : ℝ}

theorem Pair.pos (x : Pair a q L) : 0 ≤ L :=
  nonneg_iff_posSemidef.mpr x.inv.1.posSemidef

theorem Pair.root (x : Pair a q L) : a 0 = L * q 0 * L := by
  have e := (Matrix.isUnit_iff_isUnit_det L).mp x.inv.1.isUnit
  rw [x.inv.2.1,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.mul_nonsing_inv L e,
    one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul L e,mul_one]

theorem Pair.symm (x : Pair a q L) (hs : s ∈ Ico (0:ℝ) 1) : (a s)ᵀ = a s := by
  have e : 0 ≤ a 0 := x.root.symm ▸ cong x.base (sym x.pos)
  exact sym (e.trans (x.mono ⟨le_rfl,zero_lt_one⟩ hs hs.1))

theorem Pair.upper (x : Pair a q L) (hs : s ∈ Ico (0:ℝ) 1) : L ≤ Bp a L s := by
  let _ : OrderClosedTopology (Mat ι) := cone_closed
  have he : (∫ _ in Ioc (0:ℝ) s, a s) = s • a s := by
    rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hs.1]
  have ht : head a s ≤ s • a s := by
    rw [←he]
    refine integral_mono_ae (x.ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
      (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact x.mono ⟨ht.1.le,ht.2.trans_lt hs.2⟩ hs ht.2
  exact (le_sub_iff_add_le).mpr (add_le_add le_rfl ht)

theorem inv_diff (x : Pair a q L) (y : Pair b u M) (hs : s ∈ Ico (0:ℝ) 1) :
    (H (q-u) s)ᵀ = H (q-u) s ∧
    Bp a L s - Bp b M s = Bp a L s * H (q-u) s * Bp b M s := by
  have hp := x.inv.2.2 s hs
  have hr := y.inv.2.2 s hs
  have h : H (q-u) s = C u s - C q s := by
    have e : head (q-u) s + tail (q-u) s = head (q-u) 1 :=
      Ordered.split (x.hq.minus y.hq).int (Ico_subset_Icc_self hs)
    rw [H,←e,add_sub_cancel_left,tail,Pi.sub_apply,smul_sub,C,C]
    change (∫ t in Ioc s 1, q t - u t) + _ = _
    rw [integral_sub (localInt hs.1 x.hq.int) (localInt hs.1 y.hq.int),tail,tail]
    abel
  rw [h]
  refine ⟨by simp only [transpose_sub,sym (nonneg_iff_posSemidef.mpr
    hp.1.posSemidef),sym (nonneg_iff_posSemidef.mpr hr.1.posSemidef)],?_⟩
  have hx : Bp a L s * C q s = 1 := hp.2
  have hy : C u s * Bp b M s = 1 := mul_eq_one_comm.mp hr.2
  rw [Matrix.mul_sub,hx,Matrix.sub_mul,Matrix.mul_assoc,hy,mul_one,one_mul]

theorem total (x : Pair a q L) (y : Pair b u M) :
    (head (q-u) 1)ᵀ = head (q-u) 1 ∧ L - M = L * head (q-u) 1 * M := by
  simpa [Bp,H,show ∀ f : Curves ι, head f 0 = 0 by simp [head]]
    using inv_diff x y ⟨le_rfl,zero_lt_one⟩
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.Pair.upper
#print axioms Projection.Pressure.Direct.inv_diff
#print axioms Projection.Pressure.Direct.total
