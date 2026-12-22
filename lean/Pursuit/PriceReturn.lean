import Pursuit.PriceDefect
/-! Solve Y = s Y' using the initial derivative and the right-hand
mean value bound. This also recovers the terminal multiplier. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {a q : Curves ι} {L : Mat ι} {s : ℝ}

theorem Pair.contY (p : Pair a q L) : ContinuousOn (Y a q L) (Icc 0 1) :=
  ((((continuousOn_const (c:=L)).sub (cont p.ha)).mul
    ((continuousOn_const (c:=1-head q 1)).add (cont p.hq))).sub continuousOn_const).add
    (continuousOn_id.smul (cont (a:=a*q) (p.ha.times p.hq)))

theorem Pair.ratio (p : Pair a q L) (hs : s ∈ Ioo (0:ℝ) 1) :
    Y a q L 1 = s⁻¹ • Y a q L s := by
  let F (u : ℝ) := u⁻¹ • Y a q L u
  have hd (u : ℝ) (hu : u ∈ Ico s 1) : HasDerivWithinAt F 0 (Ici u) u := by
    have hp := hs.1.trans_le hu.1
    have hv : u ∈ Ico (0:ℝ) 1 := ⟨hp.le,hu.2⟩
    have h := ((hasDerivWithinAt_id u (Ici u)).inv hp.ne').smul (p.derivative hv)
    refine h.congr_deriv ?_
    simp only [p.scale hv,Pi.inv_apply,id_eq,smul_smul,← add_smul]
    rw [show u⁻¹ + -1 / u ^ 2 * u = 0 by field_simp [hp.ne'];ring,zero_smul]
  have hc : ContinuousOn F (Icc s 1) :=
    (continuousOn_id.inv₀ (fun _ h => (hs.1.trans_le h.1).ne')).smul
      (p.contY.mono (Icc_subset_Icc_left hs.1.le))
  have e := norm_image_sub_le_of_norm_deriv_right_le_segment (C:=0)
    hc hd (fun _ _ => by simp) 1 (right_mem_Icc.mpr hs.2.le)
  simpa [F,sub_eq_zero] using e

theorem Pair.Y_end (p : Pair a q L) : Y a q L 1 = 0 := by
  have d := (p.derivative ⟨le_rfl,zero_lt_one⟩).mono Ioi_subset_Ici_self
  rw [p.delta_zero] at d
  have e := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp d
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds e ?_
  have h : Y a q L 0 = 0 := by rw [p.scale ⟨le_rfl,zero_lt_one⟩,zero_smul]
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  simpa [slope_def_module,h] using p.ratio hs

theorem Pair.origin (p : Pair a q L) : L = B a q 0 := by
  have h := p.Y_end
  rw [Y,sub_add_cancel,Matrix.mul_one,one_smul] at h
  change L = 1-head (a*q) 1 + head a 1 + (0:ℝ) • a 0
  rw [zero_smul,add_zero]
  exact sub_eq_zero.mp (by rw [show L - (1-head (a*q) 1 + head a 1) =
    L - head a 1 - 1 + head (a*q) 1 by abel];exact h)

theorem Pair.equation (p : Pair a q L) : Equation a q := by
  intro t ht
  have hz : delta a q L t = 0 := by
    rcases ht.1.eq_or_lt with h|h
    · rw [←h,p.delta_zero]
    have e := p.ratio ⟨h,ht.2⟩
    rw [p.Y_end,p.scale ht,inv_smul_smul₀ h.ne'] at e
    exact e.symm
  rw [delta,Bp,p.origin,←price_path p.ha.int ht] at hz
  change B a q t * q t = a t * (1-tail q t) - head (a*q) t
  exact sub_eq_zero.mp (by rw [show B a q t * q t - (a t * (1-tail q t) - head (a*q) t) =
    B a q t * q t - a t * (1-tail q t) + head (a*q) t by abel];exact hz)

theorem Pair.terminal {x y : Mat ι} (p : Pair a q L)
    (ha : Tendsto a (𝓝[<] 1) (𝓝 x)) (hq : Tendsto q (𝓝[<] 1) (𝓝 y))
    (hb : ∀ t ∈ Ico (0:ℝ) 1, q t ≤ 1) :
    (1-y).PosDef ∧ 1 + x - head (a*q) 1 = (1-y)⁻¹ := by
  have e := endpoint p.ha.int p.hq.int ha hq hb (fun s hs => by
    rw [price_path p.ha.int hs,←p.origin]
    exact (p.inv.2.2 s hs).2)
  refine ⟨e.1,?_⟩
  rw [←e.2]
  change 1 + x - head (a*q) 1 = 1 - head (a*q) 1 + x
  abel

end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.Pair.ratio
#print axioms Projection.Pressure.Direct.Pair.Y_end
#print axioms Projection.Pressure.Direct.Pair.origin
#print axioms Projection.Pressure.Direct.Pair.equation
#print axioms Projection.Pressure.Direct.Pair.terminal
