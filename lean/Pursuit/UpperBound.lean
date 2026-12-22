import Pursuit.PathTree
import Pursuit.SceneRows
import Pursuit.TightEvent
/-! **The upper bound of the pressure formula.** For every step path the pressure is eventually at most
the cost of the path plus the row term, up to any error. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Clock Projection.Clock.Bulk
open Projection.Pressure.Direct (Bp source spin)

section near
variable {r : Type} [Fintype r] [DecidableEq r]

/-- A symmetric matrix is at most its norm. -/
theorem symm_le {M : Mat r} (hM : M.IsHermitian) : M ≤ ‖M‖ • (1 : Mat r) := by
  rw [← sub_nonneg, nonneg_iff_posSemidef]
  refine PosSemidef.of_dotProduct_mulVec_nonneg ((isHermitian_one.smul (IsSelfAdjoint.all _)).sub hM) fun x => ?_
  have a : x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x) := by
    have n := Matrix.l2_opNorm_mulVec M (toLp 2 x)
    have i := real_inner_le_norm (toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r) (toLp 2 x)
    have e : inner ℝ (toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r) (toLp 2 x) = x ⬝ᵥ (M *ᵥ x) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have q : x ⬝ᵥ x = ‖(toLp 2 x : EuclideanSpace ℝ r)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [e] at i
    rw [q, sq, ← mul_assoc]
    exact i.trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  linarith

/-- Small symmetric changes of a positive definite matrix are positive definite. -/
theorem posdef_near {L : Mat r} (hL : L.PosDef) : ∃ c > 0, ∀ M : Mat r, M.IsHermitian → ‖M‖ < c → (M + L).PosDef := by
  set C : ℝ := ‖L⁻¹‖ + 1 with hC
  have C0 : 0 < C := by positivity
  refine ⟨C⁻¹, inv_pos.mpr C0, fun M hM hc => ?_⟩
  have a : L⁻¹ ≤ ‖L⁻¹‖ • (1 : Mat r) := symm_le hL.inv.isHermitian
  have b : 0 ≤ C • (1 : Mat r) - L⁻¹ := by
    have e : C • (1 : Mat r) - L⁻¹ = (‖L⁻¹‖ • (1 : Mat r) - L⁻¹) + 1 := by rw [hC, add_smul, one_smul]; abel
    rw [e]
    exact add_nonneg (sub_nonneg.mpr a) (nonneg_iff_posSemidef.mpr PosSemidef.one)
  have d := inv_diff_nonneg hL.inv b
  have i1 : (L⁻¹)⁻¹ = L := inv_eq_left_inv (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hL.det_pos.ne'))
  have i2 : (C • (1 : Mat r))⁻¹ = C⁻¹ • 1 := inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ C0.ne', one_smul, Matrix.one_mul])
  rw [i1, i2] at d
  have f : -(‖M‖ • (1 : Mat r)) ≤ M := by
    have := symm_le hM.neg
    rw [norm_neg] at this
    exact neg_le.mp this
  have g : 0 ≤ (M - -(‖M‖ • (1 : Mat r))) + (L - C⁻¹ • 1) := add_nonneg (sub_nonneg.mpr f) d
  have e : M + L = (C⁻¹ - ‖M‖) • (1 : Mat r) + ((M - -(‖M‖ • (1 : Mat r))) + (L - C⁻¹ • 1)) := by rw [sub_smul]; abel
  rw [e]
  exact (PosDef.one.smul (sub_pos.mpr hc)).add_posSemidef (nonneg_iff_posSemidef.mp g)

theorem gap_symm {b : Mat r} (hb : b.PosDef) {δ : ℝ} (δ0 : 0 ≤ δ) : (gap b δ).IsHermitian :=
  (hb.inv.add_posSemidef (PosSemidef.one.smul δ0)).inv.isHermitian.sub hb.isHermitian
end near

variable {r : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The value of the paper's functional at one path. -/
def Pot.price (h : Pot Y (Fin r)) (ν : Measure Y) (α : ℝ) (p : Law.Path r) : ℝ := p.A + α * ∫ y, Law.chain p.steps (fun v : Law.Ev r => h.f y v.ofLp) 0 ∂ν

namespace Plan
variable {r : Type} [Fintype r] [DecidableEq r] {X : Type} [Fintype X] (T : Plan r X Y)

/-- **The end with the original rows.** -/
theorem ground_rows (n N : ℕ) : (T.series n).ground N (Real.pi / 2) = quench T.h T.ν (T.σ N) (T.E N) + (T.scene n N (0, 0)).c.lift :=
  (T.scene n N (Real.pi / 2, 0)).level_rows_end rfl rfl (T.E N)

/-- **The end with separate rows.** -/
theorem ground_free [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)] (n N : ℕ) (inv : Rotation.Invariant ((T.σ N).map fr)) {L : Mat r} (h : Fits (T.s n) T.a) (hL : L.PosDef) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1)
    (hE : (gap (Bp T.a L (code (T.s n) (T.k n))) δ + L).PosDef) (hp : 0 < (gauss (Fin (T.z.d N) × r)).real {G | gram G ∈ tight (T.z.d N) δ}) :
    (T.series n).ground N 0 ≤ (T.scene n N (0, 0)).c.lift + (T.E N).card * cellOf T.ν (T.s n) T.h (fun α l β => (T.P n).B l α β) +
      T.z.d N * cap T.a L (Bp T.a L (code (T.s n) (T.k n))) (gap (Bp T.a L (code (T.s n) (T.k n))) δ) δ - Real.log ((gauss (Fin (T.z.d N) × r)).real {G | gram G ∈ tight (T.z.d N) δ}) :=
  (T.scene n N (0, 0)).level_end rfl rfl (T.E N) (T.z.d_pos N) inv h (T.a_pos 0) (T.a_mono.monotoneOn _) hL (T.hA n) δ0 δ1 hE hp
end Plan

variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- **The upper bound.** -/
theorem pressure_upper (z : Sizes) (E : ∀ N, Finset (Fin (z.M N))) {α : ℝ} (rate : Tendsto (fun N => ((E N).card : ℝ) / z.d N) atTop (𝓝 α)) (h : Pot Y (Fin r)) (t : Sharp h)
    (ν : Measure Y) [IsProbabilityMeasure ν] (σ : ∀ N, Measure (St (z.d N) (Fin r))) [∀ N, IsProbabilityMeasure (σ N)] (inv : ∀ N, Rotation.Invariant ((σ N).map fr)) (p : Law.Path r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, quench h ν (σ N) (E N) / z.d N ≤ h.price ν α p + ε := by
  let _ : MeasurableSpace (Mat (Fin r)) := borel _
  have _ : BorelSpace (Mat (Fin r)) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat (Fin r)) := inferInstance
  have α0 : 0 ≤ α := ge_of_tendsto' rate fun N => by positivity
  by_contra bad
  rw [Filter.not_eventually] at bad
  obtain ⟨k, s, h0, h1, hm, near, cov, -⟩ := exists_grids (turns p) (turns_pos p) (fun j => p.below _)
  have F := path_fits p
  obtain ⟨a, L, Fa, am, a0, ⟨K, aK⟩, ap, ar, Lp, y⟩ := F.exists_price (path_path p) (at_pos p 0) ((at_mono p).monotoneOn _) (path_top p)
  have sub (n) (i) : ∃ j, s n j = turns p i := by obtain ⟨j, hj⟩ := cov n i; exact ⟨_, hj⟩
  have Fn (n) : Fits (s n) a := Fa.finer (h0 n) (h1 n) (hm n) (sub n)
  choose P hB hA using fun n => exists_rig (h0 n) (hm n) (at_pos p) (at_mono p) (at_cap p) a0 am
  let T : Plan (Fin r) Empty Y :=
    { k := fun n => k n + 1, s := s, h0 := h0, h1 := h1, hm := hm, near := near, P := P, z := z, E := E, α := α, rate := rate, h := h, ν := ν, σ := σ, β := p.at', a := a
      β_path := path_path p, β_mono := at_mono p, β_right := path_right p, β_pos := at_pos p, β_cap := at_cap p, a_path := ap, a_mono := am, a_right := ar, a_pos := a0, K := K, a_le := aK, hB := hB, hA := hA }
  -- the last value of the price does not depend on the tree
  set e₀ := a (code (turns p) p.l) with he₀
  have la (n) : a (code (s n) (k n + 1)) = e₀ := (Fn n).last_eq Fa
  set b := Bp a L (code (turns p) p.l) with hb
  have lb (n) : Bp a L (code (s n) (k n + 1)) = b := by rw [hb, (Fn n).bp_top, Fa.bp_top, la]
  have bp : b.PosDef := by
    have := Fa.bp_pos (am.monotoneOn _) Lp (E := 0) (by rwa [zero_add]) p.l le_rfl
    rwa [zero_add] at this
  have vol (n) : (P n).vol = e₀.trace := by rw [Rig.vol, hA n _ le_rfl, la]
  -- a small defect of the frames
  obtain ⟨c, c0, hc⟩ := posdef_near Lp
  have ct : Tendsto (fun δ => cap a L b (gap b δ) δ) (𝓝[>] 0) (𝓝 (source a L + e₀.trace / 2)) := Fa.cap_tendsto (am.monotoneOn _) Lp
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 ∧ (gap b δ + L).PosDef ∧ cap a L b (gap b δ) δ < source a L + e₀.trace / 2 + ε / 8 := by
    have n0 : Tendsto (fun δ => ‖gap b δ‖) (𝓝[>] 0) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mp (gap_tendsto bp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ)), n0.eventually (gt_mem_nhds c0), ct.eventually (gt_mem_nhds (show source a L + e₀.trace / 2 < source a L + e₀.trace / 2 + ε / 8 by linarith))] with δ d0 d1 d2 d3
    exact ⟨d0, d1, hc _ (gap_symm bp (le_of_lt d0)) d2, d3⟩
  obtain ⟨δ, δ0, δ1, δL, δc⟩ := small.exists
  -- the choice of the sizes
  choose pick hpick using fun n => (((eventually_ge_atTop n).and ((T.series n).fit angles n)).and_frequently bad).exists
  have hp : Tendsto pick atTop atTop := tendsto_atTop_mono (fun n => (hpick n).1.1) tendsto_id
  have ch := T.change_le hp (fun n => (hpick n).1.2) t inv α0 y (v := e₀.trace) (Eventually.of_forall vol) (show 0 < ε / 4 by linarith)
  have d1 := z.d_grow.comp hp
  have ti := (tight_lim (r := Fin r) δ0).comp (z.grow.comp hp)
  have tl : Tendsto (fun n => -Real.log ((gauss (Fin (z.d (pick n)) × Fin r)).real {G | gram G ∈ tight (z.d (pick n)) δ}) / z.d (pick n)) atTop (𝓝 0) := by
    have q := ti.log one_ne_zero
    rw [Real.log_one] at q
    exact q.neg.div_atTop d1
  set w := ∫ y, Law.chain p.steps (fun v : Law.Ev r => h.f y v.ofLp) 0 ∂ν with hw
  have tr : Tendsto (fun n => ((E (pick n)).card : ℝ) / z.d (pick n) * w) atTop (𝓝 (α * w)) := (rate.comp hp).mul_const w
  obtain ⟨n, q1, q2, q3, q4⟩ := (ch.and ((ti.eventually (lt_mem_nhds zero_lt_one)).and ((tl.eventually (gt_mem_nhds (show 0 < ε / 8 by linarith))).and (tr.eventually (gt_mem_nhds (show α * w < α * w + ε / 4 by linarith)))))).exists
  refine (hpick n).2 ?_
  set N := pick n with hN
  have N0 := z.d_real N
  have g1 := T.ground_rows n N
  have g2 := T.ground_free n N (inv N) (Fn n) Lp δ0 δ1 (by change (gap (Bp a L (code (s n) (k n + 1))) δ + L).PosDef; rwa [lb]) q2
  change (T.series n).ground N 0 ≤ _ + ((E N).card : ℝ) * cellOf ν (s n) h (fun α l β => (P n).B l α β) + z.d N * cap a L (Bp a L (code (s n) (k n + 1))) (gap (Bp a L (code (s n) (k n + 1))) δ) δ - _ at g2
  rw [lb] at g2
  have ce := (cell_near p (h0 n) (hm n) (hB n) (cov n) (h1 n) ν h).1
  rw [← hw] at ce
  have ce' : ((E N).card : ℝ) * cellOf ν (s n) h (fun α l β => (P n).B l α β) ≤ (E N).card * w := mul_le_mul_of_nonneg_left ce (Nat.cast_nonneg _)
  have cost := y.cost
  rw [path_spin] at cost
  change ((T.series n).ground N (Real.pi / 2) - (T.series n).ground N 0) / z.d N ≤ bil a p.at' / 2 - e₀.trace / 2 + ε / 4 at q1
  rw [div_le_iff₀ N0] at q1
  rw [neg_div, neg_lt, lt_div_iff₀ N0] at q3
  rw [div_mul_eq_mul_div, div_lt_iff₀ N0] at q4
  rw [Pot.price, ← hw, ← cost, div_le_iff₀ N0]
  change _ = quench h ν (σ N) (E N) + _ at g1
  have δc' := mul_lt_mul_of_pos_left δc N0
  simp only [Function.comp_apply] at q2
  nlinarith
end Projection.Gibbs
#print axioms Projection.Gibbs.posdef_near
#print axioms Projection.Gibbs.pressure_upper
