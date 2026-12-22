import Pursuit.FieldValue
/-! **The value of the linear field per dimension**, uniformly over the trees that carry the path. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Pressure.Direct
variable {r : Type} [Fintype r] [DecidableEq r] {a : ℝ → Mat r} {L : Mat r}

/-- The bound at a given error. -/
def cap (a : ℝ → Mat r) (L b E : Mat r) (δ : ℝ) : ℝ :=
  (b - 1).trace / 2 - Real.log b.det / 2 + δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4 +
    (∫ x, (Real.log (E + Bp a L x).det - Real.log (E + Bp a L 0).det) / x ^ 2 ∂uniform + (Real.log (E + b).det - Real.log (E + Bp a L 0).det)) / 2 + ((E + Bp a L 0)⁻¹ * a 0).trace / 2

theorem bp_zero : Bp a L 0 = L := by simp [Bp, head]

theorem Fits.sum {k : ℕ} {s : Fin k → ℝ} (h : Fits s a) (E : Mat r) :
    ∑ i : Fin k, (Real.log (E + Bp a L (code s (i + 1))).det - Real.log (E + Bp a L (code s i)).det) / s i =
      ∫ x, (Real.log (E + Bp a L x).det - Real.log (E + Bp a L 0).det) / x ^ 2 ∂uniform + (Real.log (E + Bp a L (code s k)).det - Real.log (E + Bp a L 0).det) :=
  level_sum h.h0 h.h1 h.hm (G := fun x => Real.log (E + Bp a L x).det) fun x hx => by rw [← h.bp_round hx]

/-- The error of the matrix. -/
def gap (b : Mat r) (δ : ℝ) : Mat r := (b⁻¹ + δ • (1 : Mat r))⁻¹ - b

theorem gap_top {b : Mat r} (hb : b.PosDef) {δ : ℝ} (δ0 : 0 ≤ δ) : (gap b δ + b)⁻¹ = b⁻¹ + δ • (1 : Mat r) := by
  have p : (b⁻¹ + δ • (1 : Mat r)).PosDef := hb.inv.add_posSemidef (PosSemidef.one.smul δ0)
  rw [gap, sub_add_cancel]
  exact inv_eq_left_inv (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr p.det_pos.ne'))

theorem inv_tendsto {f : ℝ → Mat r} {M : Mat r} (hM : M.PosDef) (hf : Tendsto f (𝓝[>] 0) (𝓝 M)) : Tendsto (fun δ => (f δ)⁻¹) (𝓝[>] 0) (𝓝 M⁻¹) := by
  have d : Tendsto (fun δ => (f δ).det) (𝓝[>] 0) (𝓝 M.det) := (continuous_id.matrix_det.tendsto M).comp hf
  have g : Tendsto (fun δ => (f δ).adjugate) (𝓝[>] 0) (𝓝 M.adjugate) := (continuous_id.matrix_adjugate.tendsto M).comp hf
  have e (A : Mat r) : A⁻¹ = A.det⁻¹ • A.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [e]
  exact (d.inv₀ hM.det_pos.ne').smul g

theorem gap_tendsto {b : Mat r} (hb : b.PosDef) : Tendsto (gap b) (𝓝[>] 0) (𝓝 0) := by
  have t : Tendsto (fun δ : ℝ => b⁻¹ + δ • (1 : Mat r)) (𝓝[>] 0) (𝓝 b⁻¹) := by
    have c : Continuous fun δ : ℝ => b⁻¹ + δ • (1 : Mat r) := continuous_const.add (continuous_id.smul continuous_const)
    have := c.tendsto 0
    rw [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have i := inv_tendsto hb.inv t
  have e : (b⁻¹)⁻¹ = b := inv_eq_left_inv (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.det_pos.ne'))
  rw [e] at i
  have := i.sub_const b
  rwa [sub_self] at this

section path
variable {k : ℕ} {s : Fin k → ℝ} (h : Fits s a) (h0 : 0 ≤ a 0) (mono : MonotoneOn a (Ico 0 1)) (hL : L.PosDef)
include h mono

theorem Fits.rise (i : Fin k) : 0 ≤ a (code s (i + 1)) - a (code s i) :=
  sub_nonneg.mpr (mono (h.code_in _ i.2.le) (h.code_in _ i.2) (h.code_le_succ i))

include hL in
theorem Fits.bp_pos {E : Mat r} (hE : (E + L).PosDef) (d : ℕ) (hd : d ≤ k) : (E + Bp a L (code s d)).PosDef := by
  induction d with
  | zero => rw [show code s 0 = 0 from rfl, bp_zero]; exact hE
  | succ d ih =>
    have e := h.bp_step (L := L) ⟨d, hd⟩
    simp only at e
    rw [e, ← add_assoc]
    exact (ih (by omega)).add_posSemidef ((nonneg_iff_posSemidef.mp (h.rise mono ⟨d, hd⟩)).smul (h.h0 _).le)

include hL in
/-- **The limit of the bound.** -/
theorem Fits.cap_tendsto : Tendsto (fun δ => cap a L (Bp a L (code s k)) (gap (Bp a L (code s k)) δ) δ) (𝓝[>] 0) (𝓝 (source a L + (a (code s k)).trace / 2)) := by
  have p0 (d : ℕ) (hd : d ≤ k) : (Bp a L (code s d)).PosDef := by
    have := h.bp_pos mono hL (E := 0) (by rwa [zero_add]) d hd
    rwa [zero_add] at this
  set b := Bp a L (code s k) with hb
  have t := gap_tendsto (p0 k le_rfl)
  have td (d : ℕ) (hd : d ≤ k) : Tendsto (fun δ => Real.log (gap b δ + Bp a L (code s d)).det) (𝓝[>] 0) (𝓝 (Real.log (Bp a L (code s d)).det)) := by
    have a1 : Tendsto (fun δ => gap b δ + Bp a L (code s d)) (𝓝[>] 0) (𝓝 (Bp a L (code s d))) := by
      have := t.add_const (Bp a L (code s d)); rwa [zero_add] at this
    exact ((continuous_id.matrix_det.tendsto _).comp a1).log (p0 d hd).det_pos.ne'
  have ts : Tendsto (fun δ => ∑ i : Fin k, (Real.log (gap b δ + Bp a L (code s (i + 1))).det - Real.log (gap b δ + Bp a L (code s i)).det) / s i) (𝓝[>] 0)
      (𝓝 (∑ i : Fin k, (Real.log (Bp a L (code s (i + 1))).det - Real.log (Bp a L (code s i)).det) / s i)) :=
    tendsto_finsetSum _ fun i _ => ((td _ i.2).sub (td _ i.2.le)).div_const _
  have ti : Tendsto (fun δ => ((gap b δ + Bp a L 0)⁻¹ * a 0).trace) (𝓝[>] 0) (𝓝 ((L⁻¹ * a 0).trace)) := by
    have a1 : Tendsto (fun δ => gap b δ + Bp a L 0) (𝓝[>] 0) (𝓝 L) := by
      have := t.add_const (Bp a L 0); simpa only [zero_add, bp_zero] using this
    have c : Continuous fun M : Mat r => (M * a 0).trace := (continuous_id.matrix_mul continuous_const).matrix_trace
    exact (c.tendsto _).comp (inv_tendsto hL a1)
  have tn : Tendsto (fun δ : ℝ => δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun δ : ℝ => δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4 := (continuous_id.mul continuous_const).div_const 4
    have := c.tendsto 0
    simp only [zero_mul, zero_div] at this
    exact this.mono_left nhdsWithin_le_nhds
  have all := (((tendsto_const_nhds (x := (b - 1).trace / 2 - Real.log b.det / 2)).add tn).add (ts.div_const 2)).add (ti.div_const 2)
  have z := h.sum (L := L) 0
  simp only [zero_add] at z
  rw [z] at all
  have e : (b - 1).trace / 2 - Real.log b.det / 2 + 0 + (∫ x, (Real.log (Bp a L x).det - Real.log (Bp a L 0).det) / x ^ 2 ∂uniform + (Real.log (Bp a L (code s k)).det - Real.log (Bp a L 0).det)) / 2 + (L⁻¹ * a 0).trace / 2 =
      source a L + (a (code s k)).trace / 2 := by
    have tb : b.trace = L.trace + (a (code s k)).trace - (head a 1).trace := by rw [hb, h.bp_top, trace_sub, trace_add]
    rw [← hb, bp_zero, source, trace_sub, trace_one, tb]
    ring
  rw [e] at all
  refine all.congr fun δ => ?_
  rw [cap, h.sum]

include h0 hL in
/-- **The bound for one tree.** -/
theorem Fits.beam_le {N : ℕ} [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] (hN : 0 < N) {ρ : Measure (St N r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr))
    {A : Fin (k + 1) → Mat r} (hA : ∀ d ≤ k, trail A d = a (code s d)) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (hE : (gap (Bp a L (code s k)) δ + L).PosDef) (hp : 0 < (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) :
    ∫ y, root (gauss (Fin N × r)) s ρ (fun z (u : St N r) => pair (beam A u) (Fin.cons z.1 z.2)) y ∂gauss (Fin N × r) ≤
      N * cap a L (Bp a L (code s k)) (gap (Bp a L (code s k)) δ) δ - Real.log ((gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  have b0 : (Bp a L (code s k)).PosDef := by
    have := h.bp_pos mono hL (E := 0) (by rwa [zero_add]) k le_rfl
    rwa [zero_add] at this
  set b := Bp a L (code s k) with hb
  have q := beam_mean (N := N) hN inv h.h0 A (D := fun i => gap b δ + Bp a L (code s i)) (by
      change (gap b δ + Bp a L (code s 0)).PosDef
      rw [show code s 0 = 0 from rfl, bp_zero]; exact hE) (fun i => by
      have e := h.bp_step (L := L) i
      have f := trail_succ A i.2
      rw [hA _ i.2, hA _ i.2.le] at f
      have g : a (code s (i + 1)) - a (code s i) = A i.succ * (A i.succ)ᵀ := by rw [f, add_sub_cancel_left]; rfl
      change gap b δ + Bp a L (code s (i + 1)) = gap b δ + Bp a L (code s i) + _
      rw [e, g, add_assoc]) b0 δ0 δ1 (gap_top b0 δ0.le) hp
  refine q.trans (le_of_eq ?_)
  have f0 : A 0 * (A 0)ᵀ = a 0 := by rw [← trail_first, hA 0 (Nat.zero_le _)]; rfl
  have s1 := h.sum (L := L) (gap b δ)
  rw [← hb] at s1
  rw [cap, ← s1, f0]
  rfl
end path
end Projection.Gibbs
#print axioms Projection.Gibbs.Fits.cap_tendsto
#print axioms Projection.Gibbs.Fits.beam_le
