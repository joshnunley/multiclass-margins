import Pursuit.PressurePair
/-! Noncommutative squares in the comparison of two inverse equations. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {L M B D F H E q u : Mat ι}

omit [Fintype ι] [DecidableEq ι] in
theorem sym (h : 0 ≤ L) : Lᵀ = L := by
  simpa using (nonneg_iff_posSemidef.mp h).isHermitian.eq

omit [DecidableEq ι] in
theorem cong (h : 0 ≤ L) (k : Hᵀ = H) : 0 ≤ H * L * H := by
  apply nonneg_iff_posSemidef.mpr
  simpa [k] using (nonneg_iff_posSemidef.mp h).conjTranspose_mul_mul_same H

theorem sq (h : 0 ≤ L) (k : 0 ≤ M) (e : Hᵀ = H) :
    0 ≤ trace (L * H * M * H) := by
  have i := trace_positive h (cong k e)
  rwa [sym h,← Matrix.mul_assoc,← Matrix.mul_assoc] at i

omit [DecidableEq ι] in
theorem cross (l : Lᵀ = L) (m : Mᵀ = M) (f : Fᵀ = F) (h : Hᵀ = H) :
    trace (L * H * M * F) = trace (L * F * M * H) := by
  rw [← trace_transpose,transpose_mul,transpose_mul,transpose_mul,l,m,f,h,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ L]
  simp only [Matrix.mul_assoc]

theorem running (hl : 0 ≤ L) (hm : 0 ≤ M) (hb : L ≤ B) (hd : M ≤ D)
    (hf : Fᵀ = F) (hh : Hᵀ = H) (he : E = L * F * M) :
    0 ≤ trace ((B * H * D - E) * H) - trace (E * (H-F)) := by
  have i := sq (sub_nonneg.mpr hb) (hm.trans hd) hh
  have j := sq hl (sub_nonneg.mpr hd) hh
  have k := sq hl hm (show (H-F)ᵀ = H-F by rw [transpose_sub,hh,hf])
  have e := cross (sym hl) (sym hm) hf hh
  rw [he]
  simp only [Matrix.mul_sub,Matrix.sub_mul,trace_sub] at i j k ⊢
  linarith

theorem root_estimate {L M q u E F : Mat ι} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hq : 0 ≤ q) (hu : 0 ≤ u) (hf : Fᵀ = F) (he : E = L - M) (ht : E = L * F * M) :
    0 ≤ trace ((L*q*L - M*u*M) * F) - trace (E * (q-u)) := by
  have i := sq (cong hq (sym hl)) hm hf
  have j := sq hl (cong hu (sym hm)) hf
  have e := cross (sym hl) (sym hm) hf (show (q-u)ᵀ = q-u by rw [transpose_sub,sym hq,sym hu])
  have eq : L*q*L - M*u*M = L*(q-u)*M + L*q*E + E*u*M := by
    rw [he]
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    abel
  rw [eq,ht]
  simp only [Matrix.add_mul,trace_add,Matrix.mul_assoc] at i j e ⊢
  linarith

theorem initial (hl : 0 ≤ L) (hm : 0 ≤ M) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hf : Fᵀ = F) (he : E = L - M) (ht : E = L * F * M) :
    0 ≤ trace ((L*q*L - M*u*M) * F) - trace (E * (q-u)) + trace (E * F) := by
  exact add_nonneg (root_estimate hl hm hq hu hf he ht) (by rw [ht]; exact sq hl hm hf)
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.running
#print axioms Projection.Pressure.Direct.initial
#print axioms Projection.Pressure.Direct.root_estimate
