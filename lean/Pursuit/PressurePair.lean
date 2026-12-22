import Pursuit.Tangent
/-! A bounded matrix-path pairing with the interpolation sign derived
directly from two supporting pairs, preserving multiplication order. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered

abbrev Curves (ι : Type) := ℝ → Mat ι
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a p q b u : Curves ι}

def bil (a q : Curves ι) := ∫ s, trace ((a s)ᵀ * q s) ∂uniform

theorem trace_positive {u v : Mat ι} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ trace (uᵀ * v) := by
  have he : uᵀ = u := by
    simpa using (nonneg_iff_posSemidef.mp hu).isHermitian.eq
  have h := ((nonneg_iff_posSemidef.mp hv).conjTranspose_mul_mul_same
    (CFC.sqrt u)).trace_nonneg
  rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg u)).isHermitian.eq,
    trace_mul_cycle,CFC.sqrt_mul_sqrt_self u hu] at h
  rwa [he]

theorem tr_path (ha : Path a) : Path (fun s => (a s)ᵀ) := by
  let L := (Matrix.transposeLinearEquiv ι ι ℝ ℝ).toLinearMap.toContinuousLinearMap
  obtain ⟨C,hC,hb⟩ := ha.bound
  exact ⟨L.continuous.comp_stronglyMeasurable ha.meas,‖L‖*C,
    mul_nonneg (norm_nonneg L) hC,fun s hs =>
      (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb s hs) (norm_nonneg L))⟩

theorem bil_int (ha : Path a) (hq : Path q) :
    Integrable (fun s => trace ((a s)ᵀ * q s)) uniform :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.integrable_comp
    ((tr_path ha).times hq).int

theorem sub_right (ha : Path a) (hq : Path q) (hu : Path u) :
    bil a (q-u) = bil a q - bil a u := by
  simp only [bil,Pi.sub_apply,Matrix.mul_sub,trace_sub]
  exact integral_sub (bil_int ha hq) (bil_int ha hu)

theorem sub_left (ha : Path a) (hb : Path b) (hq : Path q) :
    bil (a-b) q = bil a q - bil b q := by
  simp only [bil,Pi.sub_apply,Matrix.transpose_sub,Matrix.sub_mul,trace_sub]
  exact integral_sub (bil_int ha hq) (bil_int hb hq)

omit [DecidableEq ι] in
theorem scale_left (r : ℝ) (a q : Curves ι) :
    bil (r • a) q = r * bil a q := by
  simp only [bil,Pi.smul_apply,Matrix.transpose_smul,Matrix.smul_mul,trace_smul,smul_eq_mul,
    integral_const_mul]

def Interpolates (t α : ℝ) (a b p : Curves ι) : Prop :=
  a = (1-t) • b + t • α • p

def Dual (A S : Curves ι → ℝ) (a q : Curves ι) : Prop :=
  S a + bil a q / 2 ≤ A q

def Supports (A S : Curves ι → ℝ) (a q : Curves ι) : Prop :=
  S a + bil a q / 2 = A q

variable {A S : Curves ι → ℝ} {α t : ℝ}

theorem pair_monotone (ha : Path a) (hb : Path b) (hq : Path q) (hu : Path u)
    (hq' : Supports A S a q) (hu' : Supports A S b u)
    (hq'' : Dual A S b q) (hu'' : Dual A S a u) :
    0 ≤ bil (a-b) (q-u) := by
  have huq : Path (q-u) := hq.minus hu
  rw [sub_left ha hb huq,sub_right ha hq hu,sub_right hb hq hu]
  unfold Supports at hq' hu'
  unfold Dual at hq'' hu''
  linarith

theorem derivative_sign (ha : Path a) (hb : Path b) (hq : Path q) (hu : Path u)
    (hq' : Supports A S a q) (hu' : Supports A S b u)
    (hq'' : Dual A S b q) (hu'' : Dual A S a u)
    (ht : 0 < t) (he : Interpolates t α a b p) :
    0 ≤ bil (α • p - b) (q-u) := by
  have h := pair_monotone ha hb hq hu hq' hu' hq'' hu''
  have e : a-b = t • (α • p - b) := by
    rw [he,sub_smul,one_smul,smul_sub]
    abel
  rw [e,scale_left] at h
  exact nonneg_of_mul_nonneg_right h ht

end Projection.Pressure
#print axioms Projection.Pressure.bil_int
#print axioms Projection.Pressure.pair_monotone
#print axioms Projection.Pressure.derivative_sign

#print axioms Projection.Pressure.trace_positive
