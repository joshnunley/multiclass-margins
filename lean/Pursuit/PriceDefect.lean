import Pursuit.PriceStrict
/-! Go backwards from a price solution to the full ordered equation.
Only the primitives of the paths are differentiated. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {a q : Curves ι} {L : Mat ι} {s : ℝ}

def Y (a q : Curves ι) (L : Mat ι) (s : ℝ) :=
  (L-head a s)*(1-head q 1+head q s) - 1 + s • head (a*q) s

def delta (a q : Curves ι) (L : Mat ι) (s : ℝ) :=
  Bp a L s * q s - a s * (1-tail q s) + head (a*q) s

theorem Pair.derivative (p : Pair a q L) (hs : s ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (Y a q L) (delta a q L s) (Ici s) s := by
  have da := (hasDerivWithinAt_const s (Ici s) L).sub (deriv p.ha p.ra hs)
  have dq := (hasDerivWithinAt_const s (Ici s) ((1:Mat ι)-head q 1)).add (deriv p.hq p.rq hs)
  have dt := deriv (a:=a*q) (p.ha.times p.hq) (fun t ht => (p.ra t ht).mul (p.rq t ht)) hs
  have e := ((da.mul dq).sub_const 1).add ((hasDerivWithinAt_id s (Ici s)).smul dt)
  refine e.congr_deriv ?_
  rw [←show head q s + tail q s = head q 1 from split p.hq.int (Ico_subset_Icc_self hs)]
  simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply,zero_sub,zero_add,id_eq,one_smul,
    Matrix.neg_mul,Matrix.add_mul,Matrix.sub_mul,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,
    delta,Bp,Matrix.smul_mul]
  abel

theorem Pair.scale (p : Pair a q L) (hs : s ∈ Ico (0:ℝ) 1) :
    Y a q L s = s • delta a q L s := by
  have e : Bp a L s * C q s = 1 := (p.inv.2.2 s hs).2
  have h : 1-head q 1+head q s = 1-tail q s := by
    rw [←show head q s + tail q s = head q 1 from split p.hq.int (Ico_subset_Icc_self hs)]
    abel
  rw [Y,h,delta]
  conv_lhs => arg 1;arg 2;rw [←e]
  rw [C,Matrix.mul_sub (Bp a L s),Matrix.mul_smul,smul_add,smul_sub]
  generalize Bp a L s * q s = b
  rw [Bp,Matrix.sub_mul,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul]
  abel

theorem Pair.delta_zero (p : Pair a q L) : delta a q L 0 = 0 := by
  have h : L * (1-tail q 0) = 1 := by
    simpa [head,C] using (p.inv.2.2 0 ⟨le_rfl,zero_lt_one⟩).2
  have hr := p.root
  have e : a 0 * (1-tail q 0) = L * q 0 := by
    rw [hr,Matrix.mul_assoc _ L,h,mul_one]
  simp [delta,Bp,e,head]

end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.Pair.derivative
#print axioms Projection.Pressure.Direct.Pair.scale
#print axioms Projection.Pressure.Direct.Pair.delta_zero
