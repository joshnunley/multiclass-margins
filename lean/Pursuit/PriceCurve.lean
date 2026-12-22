import Pursuit.PricePrimitive
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def R (g f : Curves ι) (E : Mat ι) (s : ℝ) : ℝ :=
  trace (head (g*f) s) +
    (trace (head g s * (head f 1 - head f s)) - trace (E * head f s)) / s

def H (f : Curves ι) (s : ℝ) := head f 1 - head f s + s • f s

def rate (g f : Curves ι) (E : Mat ι) (s : ℝ) : ℝ :=
  (trace ((s • g s - head g s) * H f s) - trace (E * (H f s - head f 1))) / s^2

variable {g f : Curves ι} {s : ℝ}
theorem rate_eq (hg : Path g) (hf : Path f) (rg : Right g) (rf : Right f)
    (E : Mat ι) (hs : s ∈ Ioo (0:ℝ) 1) :
    HasDerivWithinAt (R g f E) (rate g f E s) (Ici s) s := by
  have hs' : s ∈ Ico (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have ht := deriv (a := g*f) (hg.times hf) (fun t ht => (rg _ ht).mul (rf _ ht)) hs'
  have hg' := deriv hg rg hs'
  have hf' := deriv hf rf hs'
  have d := tr_deriv (hg'.mul ((hasDerivWithinAt_const s (Ici s) (head f 1)).sub hf'))
  have e := tr_deriv ((hasDerivWithinAt_const s (Ici s) E).mul hf')
  have i := (tr_deriv ht).add ((d.sub e).div (hasDerivWithinAt_id s (Ici s)) hs.1.ne')
  refine i.congr_deriv ?_
  simp only [rate,H,Pi.mul_apply,Pi.sub_apply,id_eq,zero_mul,zero_add,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,trace_smul,
    trace_sub,trace_add,smul_eq_mul,mul_zero,trace_zero]
  field_simp [hs.1.ne']
  ring

theorem curve_cont (hg : Path g) (hf : Path f) (E : Mat ι) (hs : 0 < s) :
    ContinuousOn (R g f E) (Icc s 1) := by
  have i : Icc s 1 ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_left hs.le
  have d := tr_cont ((cont hg).mul (continuousOn_const (c := head f 1) |>.sub (cont hf)))
  have e := tr_cont ((continuousOn_const (c := E)).mul (cont hf))
  exact ((tr_cont (cont (a := g*f) (hg.times hf))).mono i).add
    (((d.sub e).mono i).div continuousOn_id (fun _ h => (hs.trans_le h.1).ne'))

theorem right_value (hg : Path g) (hf : Path f) (rg : Right g) (rf : Right f)
    (E : Mat ι) :
    Tendsto (R g f E) (𝓝[>] 0) (𝓝 (trace (g 0 * head f 1) - trace (E * f 0))) := by
  have z : ∀ a : Curves ι, Path a → Tendsto (head a) (𝓝[>] 0) (𝓝 0) := by
    intro a ha
    simpa [show head a 0 = 0 by simp [head]] using
      (right_head ha.int 0 ⟨le_rfl,zero_lt_one⟩).tendsto
  have d := tr_lim ((avg hg rg).mul ((tendsto_const_nhds (x := head f 1)).sub (z _ hf)))
  have e := tr_lim ((tendsto_const_nhds (x := E)).mul (avg hf rf))
  have h := (tr_lim (z (g*f) (hg.times hf))).add (d.sub e)
  rw [trace_zero,zero_add,sub_zero] at h
  refine h.congr' ?_
  filter_upwards with t
  simp only [R,Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,div_eq_mul_inv]
  ring
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.rate_eq
#print axioms Projection.Pressure.Direct.right_value
