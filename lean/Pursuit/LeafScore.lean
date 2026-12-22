import Pursuit.CascadeValue
/-! A row score is a bounded measurable log weight on history and the
independent terminal seed. The seed is averaged only at the terminal step. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P V : Type} [MeasurableSpace P] [MeasurableSpace V]
    {c s : ℝ} {f : P → ℝ}

structure RowScore (P V : Type) [MeasurableSpace P] [MeasurableSpace V] (c : ℝ) where
  h : P × V → ℝ
  meas : Measurable h
  bound : ∀ z, |h z| ≤ c
  pos : 0 ≤ c

variable (μ : Measure P) [IsProbabilityMeasure μ]

theorem bounded_step (hs : 0 < s) (hf : Measurable f) (hb : ∀ p, |f p| ≤ c) :
    FiniteStep s μ f ∧ |up s μ f| ≤ c := by
  have hm := (hf.const_mul s).exp
  have he (p) : Real.exp (s * f p) ∈ Icc (Real.exp (s * -c)) (Real.exp (s*c)) :=
    ⟨Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hb p)).1 hs.le),
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (hb p)).2 hs.le)⟩
  have h := Replica.normalizer_bounds (μ:=μ) (Real.exp_pos _) hm he
  have hl := Real.log_le_log (Real.exp_pos _) h.1
  have hu := Real.log_le_log ((Real.exp_pos _).trans_le h.1) h.2
  rw [Real.log_exp] at hl hu
  refine ⟨⟨hs,hf,Replica.weight_int hm (u:=Real.exp (s*c))
    (fun p => ⟨(Real.exp_pos _).le,(he p).2⟩)⟩,?_⟩
  rw [up,abs_le,le_div_iff₀ hs,div_le_iff₀ hs,mul_comm (-c),mul_comm c]
  exact ⟨hl,hu⟩

variable (ν : Measure V) [IsProbabilityMeasure ν]

def RowScore.last (r : RowScore P V c) (p : P) := up 1 ν (fun v => r.h (p,v))

theorem RowScore.meas_last (r : RowScore P V c) : Measurable (r.last ν) :=
  recursion_meas 1 (ProbabilityTheory.Kernel.const P ν) r.meas

def RowScore.root (r : RowScore P V c) := leaf (r.last ν) (r.meas_last ν)

theorem RowScore.abs (r : RowScore P V c) (p : P) : |(r.root ν).energy p| ≤ c :=
  (bounded_step ν zero_lt_one (r.meas.comp measurable_prodMk_left) (fun v => r.bound (p,v))).2

theorem RowScore.term (r : RowScore P V c) (p : P) :
    (r.root ν).weighted p () = ∫ v, Real.exp (r.h (p,v)) ∂ν := by
  have h := (bounded_step ν zero_lt_one (r.meas.comp measurable_prodMk_left)
      (fun v => r.bound (p,v))).1
  change Real.exp (up 1 ν (fun v => r.h (p,v))) = _
  erw [up,div_one,Real.exp_log h.Z_pos,Z]
  simp only [one_mul,Function.comp_apply]

end Projection.Cascade
#print axioms Projection.Cascade.bounded_step
#print axioms Projection.Cascade.RowScore.meas_last
#print axioms Projection.Cascade.RowScore.abs
#print axioms Projection.Cascade.RowScore.term
