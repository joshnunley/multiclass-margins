import Pursuit.Crown
/-! **The entropy term along lower approximations.** If step paths increase to a limit path from below and
the limit path has a bounded dual path, the entropy terms of the step paths are at most the one of the
limit path, up to an error that vanishes. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered Projection.Observation Projection.Pressure
open Projection.Pressure.Direct (Bp source spin)
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The difference of log determinants above a multiple of the identity. -/
theorem logdet_gap {A B : Mat r} {c : ℝ} (c0 : 0 < c) (hB : c • (1 : Mat r) ≤ B) (h : B ≤ A) : Real.log A.det - Real.log B.det ≤ c⁻¹ * (A - B).trace := by
  have d : 0 ≤ A - B := sub_nonneg.mpr h
  have pc : (c • (1 : Mat r)).PosDef := PosDef.one.smul c0
  have cinv : (c • (1 : Mat r))⁻¹ = c⁻¹ • 1 := inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ c0.ne', one_smul, mul_one])
  have above (t : ℝ) (ht : 0 ≤ t) : c • (1 : Mat r) ≤ B + t • (A - B) := hB.trans (le_add_of_nonneg_right (smul_nonneg ht d))
  have pd (t : ℝ) (ht : 0 ≤ t) : (B + t • (A - B)).PosDef := by
    have := pc.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (above t ht))); rwa [add_sub_cancel] at this
  have e := Projection.Scale.price_line fun t (ht : t ∈ Icc (0:ℝ) 1) => pd t ht.1
  rw [add_sub_cancel] at e
  rw [← e]
  have b (t : ℝ) (ht : t ∈ Set.uIoc (0:ℝ) 1) : ‖((B + t • (A - B))⁻¹ * (A - B)).trace‖ ≤ c⁻¹ * (A - B).trace := by
    rw [uIoc_of_le zero_le_one] at ht
    have p := pd t ht.1.le
    have i0 : 0 ≤ (B + t • (A - B))⁻¹ := nonneg_iff_posSemidef.mpr p.inv.posSemidef
    have s : ((B + t • (A - B))⁻¹)ᵀ = (B + t • (A - B))⁻¹ := by
      have := p.inv.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
    have n := trace_positive i0 d
    rw [s] at n
    have u : 0 ≤ c⁻¹ • (1 : Mat r) - (B + t • (A - B))⁻¹ := by
      rw [← cinv]; exact inv_diff_nonneg pc (sub_nonneg.mpr (above t ht.1.le))
    have v := trace_positive u d
    rw [transpose_sub, transpose_smul, transpose_one, s, Matrix.sub_mul, smul_mul_assoc, one_mul, trace_sub, trace_smul, smul_eq_mul] at v
    rw [Real.norm_of_nonneg n]; linarith
  have := intervalIntegral.norm_integral_le_of_norm_le_const b
  rw [sub_zero, abs_one, mul_one] at this
  exact (le_abs_self _).trans this

section means
variable {u : Curves r}

/-- The growth of a path at a time. -/
def climbOf (u : Curves r) (s : ℝ) : Mat r := s • u s - head u s

theorem climbOf_nonneg (hu : Path u) (mu : Monotone u) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0 ≤ climbOf u s := by
  let _ : OrderClosedTopology (Mat r) := cone_closed
  have he : (∫ _ in Ioc (0:ℝ) s, u s) = s • u s := by rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left hs.1]
  refine sub_nonneg.mpr ?_
  rw [← he]
  refine integral_mono_ae (hu.int.mono_set (Ioc_subset_Ioc_right hs.2)) (integrable_const _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact mu ht.2

/-- **The mean growth of a path.** -/
theorem mean_climb (hu : Path u) (mu : Monotone u) (ru : Right u) :
    Integrable (fun s => (climbOf u s).trace / s ^ 2) uniform ∧ ∫ s, (climbOf u s).trace / s ^ 2 ∂uniform = (head u 1).trace - (u 0).trace := by
  let l : Mat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap r ℝ ℝ)
  have hl (A : Mat r) : l A = A.trace := rfl
  let H : ℝ → ℝ := fun s => (head u s).trace
  have cH : ContinuousOn H (Icc 0 1) := l.continuous.comp_continuousOn (Direct.cont hu)
  have dH {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) : HasDerivWithinAt H (u s).trace (Ici s) s := l.hasFDerivAt.comp_hasDerivWithinAt s (Direct.deriv hu ru hs)
  have H0 : H 0 = 0 := by simp [H, head]
  let F : ℝ → ℝ := fun s => if s = 0 then (u 0).trace else s⁻¹ * H s
  have Fn {s : ℝ} (hs : s ≠ 0) : F s = s⁻¹ * H s := if_neg hs
  have cF : ContinuousOn F (Icc 0 1) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · subst h
      have t := (hasDerivWithinAt_iff_tendsto_slope.mp (dH ⟨le_rfl, zero_lt_one⟩))
      rw [← continuousWithinAt_sdiff_self]
      have t' : Tendsto (slope H 0) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 (u 0).trace) := t.mono_left (nhdsWithin_mono _ (sdiff_subset_sdiff_left Icc_subset_Ici_self))
      have F0 : F 0 = (u 0).trace := if_pos rfl
      rw [ContinuousWithinAt, F0]
      refine t'.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      rw [slope_def_field, H0, sub_zero, sub_zero, Fn hy.2, div_eq_inv_mul]
    · have a : ContinuousWithinAt (fun s => s⁻¹ * H s) (Icc 0 1) s := (continuousAt_inv₀ h.ne').continuousWithinAt.mul (cH s hs)
      refine a.congr_of_eventuallyEq ?_ (Fn h.ne')
      exact mem_nhdsWithin_of_mem_nhds ((lt_mem_nhds h).mono fun y hy => Fn hy.ne')
  have dF (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivWithinAt F ((climbOf u s).trace / s ^ 2) (Ioi s) s := by
    have a := ((hasDerivAt_inv hs.1.ne').hasDerivWithinAt (s := Ioi s)).mul ((dH ⟨hs.1.le, hs.2⟩).mono Ioi_subset_Ici_self)
    have b : HasDerivWithinAt (fun s => s⁻¹ * H s) ((climbOf u s).trace / s ^ 2) (Ioi s) s := by
      refine a.congr_deriv ?_
      rw [climbOf, trace_sub, trace_smul, smul_eq_mul]
      change _ = (s * (u s).trace - H s) / s ^ 2
      field_simp [hs.1.ne']
      ring
    exact b.congr (fun y hy => Fn (hs.1.trans hy).ne') (Fn hs.1.ne')
  have p (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : 0 ≤ (climbOf u s).trace / s ^ 2 :=
    div_nonneg (nonneg_iff_posSemidef.mp (climbOf_nonneg hu mu ⟨hs.1.le, hs.2.le⟩)).trace_nonneg (sq_nonneg s)
  have i := intervalIntegral.integrableOn_deriv_right_of_nonneg cF dF p
  have e := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one cF dF ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr i)
  refine ⟨i, ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one] at e
  refine Eq.trans e ?_
  rw [Fn one_ne_zero, inv_one, one_mul]
  change H 1 - (if (0:ℝ) = 0 then (u 0).trace else _) = _
  rw [if_pos rfl]

theorem C_zero (u : Curves r) : C u 0 = 1 - head u 1 := by rw [C, zero_smul, sub_zero]; rfl

theorem C_drop (hu : Path u) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : C u 0 - C u s = climbOf u s := by
  have a := Projection.Ordered.split hu.int hs
  have b : tail u 0 = head u 1 := rfl
  rw [C, C, climbOf, zero_smul, ← a]
  change 1 - (head u s + tail u s) - 0 - (1 - tail u s - s • u s) = _
  abel

/-- The entropy integrand. -/
def ebb (u : Curves r) (s : ℝ) : ℝ := (Real.log (C u 0).det - Real.log (C u s).det) / s ^ 2

theorem ebb_meas (hu : Path u) : StronglyMeasurable (ebb u) := by
  have m : StronglyMeasurable (C u) := ((stronglyMeasurable_const (b := (1 : Mat r))).sub hu.post.meas).sub (stronglyMeasurable_id.smul hu.meas)
  have d : Measurable fun s => (C u s).det := (continuous_id.matrix_det.comp_stronglyMeasurable m).measurable
  exact ((measurable_const.sub (Real.measurable_log.comp d)).div (measurable_id.pow_const 2)).stronglyMeasurable

theorem ebb_ok (hu : Path u) (mu : Monotone u) (ru : Right u) {c : ℝ} (c0 : 0 < c) (low : ∀ s ∈ Ico (0:ℝ) 1, c • (1 : Mat r) ≤ C u s) :
    Integrable (ebb u) uniform ∧ ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ ebb u s ∧ ebb u s ≤ c⁻¹ * ((climbOf u s).trace / s ^ 2) := by
  have key : ∀ s ∈ Ico (0:ℝ) 1, 0 ≤ ebb u s ∧ ebb u s ≤ c⁻¹ * ((climbOf u s).trace / s ^ 2) := by
    intro s hs
    have h := climbOf_nonneg hu mu ⟨hs.1, hs.2.le⟩
    have e := C_drop hu ⟨hs.1, hs.2.le⟩
    have le : C u s ≤ C u 0 := by rw [← sub_nonneg, e]; exact h
    have pd : (C u s).PosDef := by
      have := (PosDef.one.smul c0).add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (low s hs))); rwa [add_sub_cancel] at this
    have g := logdet_gap c0 (low s hs) le
    rw [e] at g
    refine ⟨div_nonneg (sub_nonneg.mpr (logdet_mono pd le)) (sq_nonneg s), ?_⟩
    rw [ebb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right g (sq_nonneg s)
  refine ⟨((mean_climb hu mu ru).1.const_mul c⁻¹).mono' (ebb_meas hu).aestronglyMeasurable ?_, key⟩
  filter_upwards [inside] with s hs
  rw [Real.norm_of_nonneg (key s hs).1]
  exact (key s hs).2
end means

/-- **The entropy term along lower approximations.** -/
theorem spin_low {q : Curves r} (hq : Path q) (mq : Monotone q) (rq : Right q) (cq : ∀ x, q x ≤ 1) {c : ℝ} (c0 : 0 < c) (low : ∀ s ∈ Ico (0:ℝ) 1, c • (1 : Mat r) ≤ C q s)
    {u : ℕ → Curves r} (hu : ∀ n, Path (u n)) (mu : ∀ n, Monotone (u n)) (ru : ∀ n, Right (u n)) (pu : ∀ n x, 0 ≤ u n x) (le : ∀ n, ∀ x ∈ Ico (0:ℝ) 1, u n x ≤ q x)
    (lim0 : Tendsto (fun n => u n 0) atTop (𝓝 (q 0))) (lim : ∀ᵐ x ∂uniform, Tendsto (fun n => u n x) atTop (𝓝 (q x))) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, spin (u n) ≤ spin q + ε := by
  let _ : OrderClosedTopology (Mat r) := cone_closed
  have z0 : (0:ℝ) ∈ Ico (0:ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have b1 (n) (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) : ‖u n x‖ ≤ 1 := Direct.contraction (pu n x) ((le n x hx).trans (cq x))
  have ins (I : Set ℝ) (hI : I ⊆ Ioc 0 1) : ∀ᵐ x ∂volume.restrict I, x ∈ Ico (0:ℝ) 1 := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono hI le_rfl)).ae_le inside
  have hl (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : Tendsto (fun n => head (u n) s) atTop (𝓝 (head q s)) := by
    have I := ins (Ioc 0 s) (Ioc_subset_Ioc_right hs.2)
    have I' := (Measure.absolutelyContinuous_of_le (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2 : Ioc 0 s ⊆ Ioc (0:ℝ) 1) le_rfl)).ae_le lim
    exact tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (hu n).meas.aestronglyMeasurable) (integrable_const _) (fun n => I.mono fun x hx => b1 n x hx) I'
  have C0 : Tendsto (fun n => C (u n) 0) atTop (𝓝 (C q 0)) := by
    simp only [C_zero]; exact (hl 1 ⟨zero_le_one, le_rfl⟩).const_sub 1
  have cl (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (ls : Tendsto (fun n => u n s) atTop (𝓝 (q s))) : Tendsto (fun n => climbOf (u n) s) atTop (𝓝 (climbOf q s)) := (ls.const_smul s).sub (hl s ⟨hs.1, hs.2.le⟩)
  have Cs (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) (ls : Tendsto (fun n => u n s) atTop (𝓝 (q s))) : Tendsto (fun n => C (u n) s) atTop (𝓝 (C q s)) := by
    have e (w : Curves r) (hw : Path w) : C w s = C w 0 - climbOf w s := by rw [← C_drop hw ⟨hs.1, hs.2.le⟩]; abel
    rw [e q hq]
    simp only [fun n => e (u n) (hu n)]
    exact C0.sub (cl s hs ls)
  have low' (n) (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : c • (1 : Mat r) ≤ C (u n) s := by
    refine (low s hs).trans ?_
    have t : tail (u n) s ≤ tail q s := by
      refine integral_mono_ae ((hu n).int.mono_set (Ioc_subset_Ioc_left hs.1)) (hq.int.mono_set (Ioc_subset_Ioc_left hs.1)) ?_
      exact (ins (Ioc s 1) (Ioc_subset_Ioc_left hs.1)).mono fun x hx => le n x hx
    exact sub_le_sub (sub_le_sub_left t 1) (smul_le_smul_of_nonneg_left (le n s hs) hs.1)
  have pd (s : ℝ) (hs : s ∈ Ico (0:ℝ) 1) : (C q s).PosDef := by
    have := (PosDef.one.smul c0).add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (low s hs))); rwa [add_sub_cancel] at this
  have okq := ebb_ok hq mq rq c0 low
  have ok (n) := ebb_ok (hu n) (mu n) (ru n) c0 (low' n)
  have mq' := mean_climb hq mq rq
  have mu' (n) := mean_climb (hu n) (mu n) (ru n)
  have F := fatou_low (μ := uniform) (f := fun n s => c⁻¹ * ((climbOf (u n) s).trace / s ^ 2) - ebb (u n) s) (g := fun s => c⁻¹ * ((climbOf q s).trace / s ^ 2) - ebb q s)
    (Eventually.of_forall fun n => ⟨((mu' n).1.const_mul _).sub (ok n).1, inside.mono fun s hs => sub_nonneg.mpr ((ok n).2 s hs).2⟩)
    (inside.mono fun s hs => sub_nonneg.mpr (okq.2 s hs).2)
    (by
      filter_upwards [inside, lim] with s hs ls
      have t1 : Tendsto (fun n => (climbOf (u n) s).trace) atTop (𝓝 (climbOf q s).trace) := (continuous_id.matrix_trace.tendsto _).comp (cl s hs ls)
      exact ((t1.div_const _).const_mul _).sub (((logdet_lim (pd 0 z0) C0).sub (logdet_lim (pd s hs) (Cs s hs ls))).div_const _)) (half_pos hε)
  have m : Tendsto (fun n => c⁻¹ * ((head (u n) 1).trace - (u n 0).trace)) atTop (𝓝 (c⁻¹ * ((head q 1).trace - (q 0).trace))) :=
    (((continuous_id.matrix_trace.tendsto _).comp (hl 1 ⟨zero_le_one, le_rfl⟩)).sub ((continuous_id.matrix_trace.tendsto _).comp lim0)).const_mul _
  have w : Tendsto (fun n => ((C (u n) 0)⁻¹ * u n 0).trace + Real.log (C (u n) 0).det) atTop (𝓝 (((C q 0)⁻¹ * q 0).trace + Real.log (C q 0).det)) :=
    ((continuous_id.matrix_trace.tendsto _).comp ((inv_lim (pd 0 z0) C0).mul lim0)).add (logdet_lim (pd 0 z0) C0)
  have T := (m.add w).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  filter_upwards [F, T] with n h1 h2
  rw [integral_sub (mq'.1.const_mul _) okq.1, integral_sub ((mu' n).1.const_mul _) (ok n).1, integral_const_mul, integral_const_mul, mq'.2, (mu' n).2] at h1
  have e (w : Curves r) : spin w = (((C w 0)⁻¹ * w 0).trace + Real.log (C w 0).det + ∫ s, ebb w s ∂uniform) / 2 := rfl
  rw [e, e]
  linarith

/-- **A dual path bounds the resolvent from below.** -/
theorem pair_low {a q : Curves r} {L : Mat r} (y : Direct.Pair a q L) : ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Ico (0:ℝ) 1, c • (1 : Mat r) ≤ C q s := by
  obtain ⟨K, K0, hK⟩ := y.ha.bound
  obtain ⟨K', K0', hK'⟩ := y.ha.pre.bound
  have pL := y.inv.1
  set b : ℝ := ‖L‖ + K + K' + 1 with hb
  have b0 : 0 < b := by have := norm_nonneg L; positivity
  refine ⟨b⁻¹, inv_pos.mpr b0, fun s hs => ?_⟩
  have pB : (Bp a L s).PosDef := by
    have := pL.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (y.upper hs))); rwa [add_sub_cancel] at this
  have n : ‖Bp a L s‖ ≤ b := by
    have h1 := norm_sub_le (L + s • a s) (head a s)
    have h2 := norm_add_le L (s • a s)
    have h3 : ‖s • a s‖ ≤ K := by
      rw [norm_smul, Real.norm_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hK s ⟨hs.1, hs.2.le⟩)
    have h4 := hK' s ⟨hs.1, hs.2.le⟩
    rw [Bp]; linarith
  have le : Bp a L s ≤ b • (1 : Mat r) := (symm_le pB.isHermitian).trans (smul_le_smul_of_nonneg_right n zero_le_one)
  have i := inv_diff_nonneg pB (sub_nonneg.mpr le)
  have e : C q s = (Bp a L s)⁻¹ := (inv_eq_right_inv (y.inv.2.2 s hs).2).symm
  have e' : (b • (1 : Mat r))⁻¹ = b⁻¹ • 1 := inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ b0.ne', one_smul, mul_one])
  rw [e, ← sub_nonneg, ← e']
  exact i
end Projection.Gibbs
#print axioms Projection.Gibbs.mean_climb
#print axioms Projection.Gibbs.spin_low
#print axioms Projection.Gibbs.pair_low
