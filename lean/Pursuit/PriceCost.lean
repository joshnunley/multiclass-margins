import Pursuit.PriceReturn
/-! Exact equality of the trial source expression and the spin cost
minus its linear price at any inverse pair. The formulas here use
ordinary real integrals. Analytic finiteness, automatic for finite
steps away from singular endpoints, is a separate issue. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {a q : Curves ι} {L : Mat ι} {s : ℝ}

def spin (q : Curves ι) : ℝ :=
  (trace ((C q 0)⁻¹ * q 0) + Real.log (C q 0).det +
    ∫ s, (Real.log (C q 0).det - Real.log (C q s).det) / s^2 ∂uniform) / 2

def source (a : Curves ι) (L : Mat ι) : ℝ :=
  (trace L - Fintype.card ι - Real.log L.det - trace (head a 1) + trace (L⁻¹ * a 0) +
    ∫ s, (Real.log (Bp a L s).det - Real.log L.det) / s^2 ∂uniform) / 2

theorem Pair.trace_origin (p : Pair a q L) :
    L.trace - Fintype.card ι = (head a 1).trace - bil a q := by
  have h := weak_end p.ha p.hq (fun _ h => p.symm h)
  rw [←h,p.origin]
  change Matrix.trace (1 - head (a*q) 1 + head a 1 + (0:ℝ) • a 0) - _ = _
  rw [zero_smul,add_zero,trace_add,trace_sub,trace_one]
  ring

theorem Pair.cost (p : Pair a q L) :
    source a L + bil a q / 2 = spin q := by
  have h (t) (ht : t ∈ Ico (0:ℝ) 1) : Bp a L t * C q t = 1 := (p.inv.2.2 t ht).2
  have e (t) (ht : t ∈ Ico (0:ℝ) 1) :
      Real.log (Bp a L t).det = -Real.log (C q t).det := by
    rw [←Matrix.inv_eq_left_inv (h _ ht),Matrix.det_nonsing_inv,Ring.inverse_eq_inv,Real.log_inv]
  have he : L * C q 0 = 1 := by simpa [Bp,head] using h 0 ⟨le_rfl,zero_lt_one⟩
  have hl : Real.log L.det = -Real.log (C q 0).det := by
    simpa [Bp,head] using e 0 ⟨le_rfl,zero_lt_one⟩
  have hz : trace ((C q 0)⁻¹ * q 0) = trace (L⁻¹ * a 0) := by
    rw [Matrix.inv_eq_left_inv he,p.inv.2.1,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det L).mp p.inv.1.isUnit),
      one_mul,trace_mul_comm]
  have hint : (∫ t, (Real.log (Bp a L t).det - Real.log L.det) / t^2 ∂uniform) =
      ∫ t, (Real.log (C q 0).det - Real.log (C q t).det) / t^2 ∂uniform := by
    apply integral_congr_ae
    filter_upwards [inside] with t ht
    rw [e t ht,hl,neg_sub_neg]
  rw [source,spin,hint,hl,hz,p.trace_origin]
  ring

theorem spin_eq {u : Curves ι} (h : EqOn q u (Ico (0:ℝ) 1)) :
    spin q = spin u := by
  have he (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : C q s = C u s := by
    have ht : tail q s = tail u s := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae
        (show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by simp [ae_iff])] with t ht hn
      exact h ⟨hs.1.trans ht.1.le,ht.2.lt_of_ne hn⟩
    rw [C,C,ht,h hs]
  rw [spin,spin,he 0 ⟨le_rfl,zero_lt_one⟩,h ⟨le_rfl,zero_lt_one⟩]
  congr 2
  apply integral_congr_ae
  filter_upwards [inside] with t ht
  rw [he t ht]
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.spin_eq
#print axioms Projection.Pressure.Direct.Pair.trace_origin
#print axioms Projection.Pressure.Direct.Pair.cost
