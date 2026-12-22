import Pursuit.Push
import Pursuit.CostPass
/-! The cooled value is at most half the budget plus the recursion of a schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem cont_inv {A : Type*} [TopologicalSpace A] {M : A → Mt r} (hM : Continuous M) (hp : ∀ a, (M a).PosDef) :
    Continuous fun a => (M a)⁻¹ := by
  have h : (fun a => (M a)⁻¹) = fun a => (M a).det⁻¹ • (M a).adjugate := by
    funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (hM.matrix_det.inv₀ fun a => (hp a).det_pos.ne').smul hM.matrix_adjugate

theorem Path.A_nonneg (p : Path r) : 0 ≤ p.A := by
  have hR := p.resolvent
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, Real.log (1 - t • p.E p.l).det + ∑ j ∈ Finset.range p.l,
      (Real.log (1 - t • p.E j).det - Real.log (1 - t • p.E (j + 1)).det) / p.tm (j + 1) ≤ 2 * p.A := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [p.A_eq]
    refine le_trans ?_ (hR.scale ht.1 ht.2.le)
    rw [Scale.cost2]
    have := trace_mul_nonneg (hR.posDef (Nat.zero_le _) ht.1 ht.2.le).inv.posSemidef (p.jump_psd 0)
    have := mul_nonneg ht.1.le this
    linarith
  have hl (j : ℕ) : Tendsto (fun t : ℝ => Real.log (1 - t • p.E j).det) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun t : ℝ => (1 - t • p.E j).det := by
      have : Continuous fun t : ℝ => 1 - t • p.E j := by fun_prop
      exact this.matrix_det
    have h1 := (hc.tendsto 0).log (by simp)
    simp only [zero_smul, sub_zero, det_one, Real.log_one] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h2 := (hl p.l).add (tendsto_finsetSum (Finset.range p.l) fun j _ => ((hl j).sub (hl (j + 1))).div_const (p.tm (j + 1)))
  simp only [sub_zero, zero_div, Finset.sum_const_zero, add_zero] at h2
  have := le_of_tendsto h2 h
  linarith

namespace Sched
variable (S : Sched r)

/-- The factor that makes room for the terminal noise. -/
def T (x : ℝ) : Mt r := 1 - (x / 2) • S.final
/-- The shrunk increments. -/
def aX (x : ℝ) (j : ℕ) : Mt r := S.T x * S.a j * S.T x
/-- The terminal weight in the approximation. -/
def CX (x : ℝ) : Mt r := S.final - (x / 4) • (S.final * S.final)
/-- Coefficients made strictly increasing. -/
def lamX (x : ℝ) (j : ℕ) : ℝ := S.lam j + (j + 1) * x
/-- The times of the approximating path. -/
def tmX (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => x * S.lamX x k

theorem T_herm (x : ℝ) : (S.T x).IsHermitian := by
  unfold T IsHermitian
  rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, S.pos.1.eq]; simp

theorem T_sq (x : ℝ) : 1 - S.T x * S.T x = x • S.CX x := by
  unfold T CX
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  module

theorem aX_psd (x : ℝ) (j : ℕ) : (S.aX x j).PosSemidef := by
  have := (S.psd j).mul_mul_conjTranspose_same (S.T x)
  rwa [(S.T_herm x).eq] at this

theorem aX_sum (x : ℝ) : ∑ j ∈ Finset.range S.m, S.aX x j = S.T x * S.T x := by
  unfold aX
  rw [← Finset.sum_mul, ← Finset.mul_sum, S.sum, Matrix.mul_one]

theorem CX_le {x : ℝ} (hx : 0 ≤ x) : S.CX x ≤ S.final := by
  rw [Matrix.le_iff, CX, sub_sub_cancel]
  have := posSemidef_conjTranspose_mul_self S.final
  rw [S.pos.1.eq] at this
  exact this.smul (by positivity)

theorem CX_pos {x : ℝ} (hx : 0 ≤ x) (h : x * ‖act S.final‖ < 4) : (S.CX x).PosDef := by
  obtain ⟨q, h1, h2⟩ := sq_tilt S.pos.posSemidef
  have h3 : (1 - (x / 4) • S.final).PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
    · unfold IsHermitian
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, S.pos.1.eq]; simp
    · have hv' : 0 < ‖(toLp 2 v : Ev r)‖ := norm_pos_iff.mpr fun h0 => hv (by simpa using congrArg ofLp h0)
      have e : star v ⬝ᵥ (1 - (x / 4) • S.final) *ᵥ v = ‖(toLp 2 v : Ev r)‖ ^ 2 - x / 4 * ⟪(toLp 2 v : Ev r), act S.final (toLp 2 v)⟫ := by
        have := inner_toEuclideanCLM (1 - (x / 4) • S.final) (toLp 2 v) (toLp 2 v)
        simp only [star_trivial]
        rw [← this, map_sub, map_one, map_smul, ← real_inner_self_eq_norm_sq]
        simp [inner_sub_right, inner_smul_right]
      rw [e]
      have h4 := (real_inner_le_norm (toLp 2 v : Ev r) (act S.final (toLp 2 v))).trans
        (mul_le_mul_of_nonneg_left ((act S.final).le_opNorm (toLp 2 v)) hv'.le)
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ x / 4)
      have h6 : x / 4 * (‖(toLp 2 v : Ev r)‖ * (‖act S.final‖ * ‖(toLp 2 v : Ev r)‖)) < ‖(toLp 2 v : Ev r)‖ ^ 2 := by
        have : x / 4 * (‖(toLp 2 v : Ev r)‖ * (‖act S.final‖ * ‖(toLp 2 v : Ev r)‖)) = x * ‖act S.final‖ / 4 * ‖(toLp 2 v : Ev r)‖ ^ 2 := by ring
        rw [this]
        have h7 : x * ‖act S.final‖ / 4 < 1 := by linarith
        nlinarith [pow_pos hv' 2]
      linarith
  have hq : IsUnit q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have : IsUnit (q * q).det := by rw [h2]; exact (Matrix.isUnit_iff_isUnit_det _).mp S.pos.isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have h4 := (hq.posDef_star_right_conjugate_iff).mpr h3
  have h5 : q * (1 - (x / 4) • S.final) * star q = S.CX x := by
    rw [star_eq_conjTranspose, h1.eq, CX, ← h2]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
  rwa [h5] at h4

theorem lamX_pos {x : ℝ} (hx : 0 < x) (j : ℕ) : 0 < S.lamX x j := by
  have := S.nonneg j; unfold lamX; positivity

/-- Bound for the coefficients. -/
def Lam : ℝ := S.lam S.m + S.m + 1

theorem lamX_le {x : ℝ} (hx1 : x ≤ 1) {j : ℕ} (hj : j < S.m) : S.lamX x j ≤ S.Lam := by
  have h1 := S.mono hj.le
  have h2 : (j:ℝ) + 1 ≤ S.m := by exact_mod_cast hj
  have h3 : ((j:ℝ) + 1) * x ≤ (j + 1) * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
  unfold lamX Lam; linarith

theorem Lam_pos : 0 < S.Lam := by have := S.nonneg S.m; unfold Lam; positivity

theorem tmX_strict {x : ℝ} (hx : 0 < x) : StrictMono (S.tmX x) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  cases k with
  | zero => exact mul_pos hx (S.lamX_pos hx 0)
  | succ k =>
    refine mul_lt_mul_of_pos_left ?_ hx
    have := S.mono (Nat.le_succ k)
    unfold lamX; push_cast; simp only [Nat.succ_eq_add_one] at this; nlinarith

/-- Small enough values. -/
structure Small (x : ℝ) : Prop where
  pos : 0 < x
  one : x ≤ 1
  lam : x * S.Lam < 1
  fin : x * ‖act S.final‖ < 4

theorem small_eventually : ∀ᶠ x in 𝓝[>] (0:ℝ), S.Small x := by
  have h1 : ∀ᶠ x in 𝓝 (0:ℝ), x * S.Lam < 1 := by
    have : Continuous fun x : ℝ => x * S.Lam := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
  have h2 : ∀ᶠ x in 𝓝 (0:ℝ), x * ‖act S.final‖ < 4 := by
    have : Continuous fun x : ℝ => x * ‖act S.final‖ := by fun_prop
    exact (this.tendsto 0).eventually (gt_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    (Iic_mem_nhds (zero_lt_one (α := ℝ)) : Iic (1:ℝ) ∈ 𝓝 0) |> fun h => mem_nhdsWithin_of_mem_nhds h] with x a b c d
  exact ⟨a, d, b, c⟩

variable {S} {x : ℝ} (hx : S.Small x)

/-- The approximating step path. -/
def Small.path : Path r where
  l := S.m
  s k := S.tmX x k
  q k := ∑ i ∈ Finset.range k, S.aX x i
  start := rfl
  increasing _ _ h := S.tmX_strict hx.pos h
  below k := by
    obtain ⟨k, hk⟩ := k
    cases k with
    | zero => exact zero_lt_one
    | succ k =>
      have := mul_le_mul_of_nonneg_left (S.lamX_le hx.one (by omega : k < S.m)) hx.pos.le
      exact this.trans_lt hx.lam
  psd := by simpa using PosSemidef.zero
  mono i := by
    have : ∑ k ∈ Finset.range ((i.succ : Fin (S.m + 1)) : ℕ), S.aX x k - ∑ k ∈ Finset.range ((i.castSucc : Fin (S.m + 1)) : ℕ), S.aX x k = S.aX x i := by
      rw [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]; abel
    rw [this]; exact S.aX_psd x i
  last := by
    rw [Fin.val_last, S.aX_sum, S.T_sq]
    exact (S.CX_pos hx.pos.le hx.fin).smul hx.pos

theorem Small.path_tm {k : ℕ} (hk : k ≤ S.m) : hx.path.tm k = S.tmX x k := by
  rw [Path.tm, dif_pos (show k < hx.path.l + 1 from Nat.lt_succ_of_le hk)]; rfl

theorem Small.path_jump_zero : hx.path.jump 0 = 0 := by
  rw [Path.jump, dif_pos (Nat.succ_pos _)]
  show ∑ i ∈ Finset.range 0, S.aX x i = 0
  simp

theorem Small.path_jump_succ {k : ℕ} (hk : k < S.m) : hx.path.jump (k + 1) = S.aX x k := by
  rw [Path.jump, dif_pos (show k + 1 < hx.path.l + 1 from Nat.succ_lt_succ hk)]
  show ∑ i ∈ Finset.range (k + 1), S.aX x i - ∑ i ∈ Finset.range k, S.aX x i = _
  rw [Finset.sum_range_succ]; abel

theorem Small.path_last : 1 - hx.path.q (Fin.last hx.path.l) = x • S.CX x := by
  show 1 - ∑ i ∈ Finset.range S.m, S.aX x i = _
  rw [S.aX_sum, S.T_sq]

variable (S) in
/-- Approximate inverse prices at the breaks. -/
def XX (x : ℝ) (j : ℕ) : Mt r := S.CX x + ∑ k ∈ Finset.range S.m, if k < j then 0 else S.lamX x k • S.aX x k

theorem Small.path_E (j : ℕ) : 1 - hx.path.E j = x • S.XX x j := by
  rw [Path.one_sub_E, hx.path_last, XX, smul_add]
  congr 1
  show ∑ i ∈ Finset.range (S.m + 1), (if i ≤ j then 0 else hx.path.tm i • hx.path.jump i) = _
  rw [Finset.sum_range_succ', if_pos (Nat.zero_le j), add_zero, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  by_cases h : k < j
  · rw [if_pos (by omega), if_pos h, smul_zero]
  · rw [if_neg (by omega), if_neg h, hx.path_tm hk', hx.path_jump_succ hk', smul_smul]; rfl

theorem XX_step {j : ℕ} (hj : j < S.m) : S.XX x (j + 1) + S.lamX x j • S.aX x j = S.XX x j := by
  rw [XX, XX, add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hj), ← Finset.sum_erase_add (Finset.range S.m) _ (Finset.mem_range.mpr hj),
    if_pos (Nat.lt_succ_self j), if_neg (lt_irrefl j), add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have := Finset.ne_of_mem_erase hk
  by_cases h : k < j
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem XX_pos {x : ℝ} (h0 : 0 ≤ x) (h : x * ‖act S.final‖ < 4) (j : ℕ) : (S.XX x j).PosDef := by
  refine (S.CX_pos h0 h).add_posSemidef (posSemidef_sum _ fun k _ => ?_)
  split_ifs
  · exact PosSemidef.zero
  · refine (S.aX_psd x k).smul ?_
    have := S.nonneg k; unfold lamX; positivity

variable (S) in
/-- Approximate budget of a segment. -/
def spendX (x : ℝ) (j : ℕ) : ℝ := ∫ t in (0:ℝ)..1, ((S.XX x (j + 1) + t • (S.lamX x j • S.aX x j))⁻¹ * S.aX x j).trace

theorem Small.path_cost : x * (2 * hx.path.A) = x * (r * Real.log x + Real.log (S.CX x).det) +
    ∑ j ∈ Finset.range S.m, S.spendX x j := by
  have hp (j) := XX_pos (S := S) hx.pos.le hx.fin j
  rw [Path.A_eq, Scale.cost2]
  simp only [one_smul, one_mul]
  rw [hx.path_jump_zero, Matrix.mul_zero, Matrix.trace_zero, zero_add, mul_add]
  have e1 : Real.log (1 - hx.path.E hx.path.l).det = r * Real.log x + Real.log (S.CX x).det := by
    rw [hx.path_E, Path.log_det_smul hx.pos (hp _)]
    congr 3
    have h0 : ∑ k ∈ Finset.range S.m, (if k < S.m then 0 else S.lamX x k • S.aX x k) = 0 :=
      Finset.sum_eq_zero fun k hk => if_pos (Finset.mem_range.mp hk)
    show S.CX x + ∑ k ∈ Finset.range S.m, (if k < S.m then 0 else S.lamX x k • S.aX x k) = _
    rw [h0, add_zero]
  rw [e1, Finset.mul_sum]
  congr 1
  show ∑ i ∈ Finset.range S.m, _ = _
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have hl := S.lamX_pos hx.pos j
  rw [hx.path_E, hx.path_E, Path.log_det_smul hx.pos (hp _), Path.log_det_smul hx.pos (hp _), hx.path_tm hj']
  have h1 := Scale.price_line (X := S.XX x (j + 1)) (Y := S.lamX x j • S.aX x j) fun t ht =>
    (hp _).add_posSemidef (((S.aX_psd x j).smul hl.le).smul ht.1)
  rw [XX_step hj'] at h1
  have h2 : ∫ t in (0:ℝ)..1, ((S.XX x (j + 1) + t • (S.lamX x j • S.aX x j))⁻¹ * (S.lamX x j • S.aX x j)).trace =
      S.lamX x j * S.spendX x j := by
    rw [spendX, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [h2] at h1
  show x * ((r * Real.log x + Real.log (S.XX x j).det - (r * Real.log x + Real.log (S.XX x (j + 1)).det)) / (x * S.lamX x j)) = _
  rw [add_sub_add_left_eq_sub, ← h1]
  have := hx.pos.ne'
  field_simp

section Limit
variable (S)

theorem T_cont : Continuous S.T := by unfold T; fun_prop
theorem aX_cont (j : ℕ) : Continuous fun x => S.aX x j := (S.T_cont.matrix_mul continuous_const).matrix_mul S.T_cont
theorem CX_cont : Continuous S.CX := by unfold CX; fun_prop
theorem lamX_cont (j : ℕ) : Continuous fun x => S.lamX x j := by unfold lamX; fun_prop
theorem XX_cont (j : ℕ) : Continuous fun x => S.XX x j := by
  unfold XX
  refine S.CX_cont.add (continuous_finsetSum _ fun k _ => ?_)
  split_ifs
  · exact continuous_const
  · exact (S.lamX_cont k).smul (S.aX_cont k)

theorem spendX_zero {j : ℕ} (hj : j < S.m) : S.spendX 0 j = S.spend j := by
  have h1 : S.T 0 = 1 := by simp [T]
  have h2 (k) : S.aX 0 k = S.a k := by simp [aX, h1]
  have h3 (k) : S.lamX 0 k = S.lam k := by simp [lamX]
  have h4 (k : ℕ) : S.XX 0 k = S.inv k := by
    rw [XX, S.inv_nat]
    simp only [h2, h3]
    congr 1
    simp [CX]
  rw [S.spend_eq hj, spendX]
  simp only [h2, h3, h4]

theorem spendX_tendsto {j : ℕ} (hj : j < S.m) : Tendsto (fun x => S.spendX x j) (𝓝[>] 0) (𝓝 (S.spend j)) := by
  obtain ⟨x₀, hx₀⟩ := S.small_eventually.exists
  let c (x : ℝ) : ℝ := max 0 (min x x₀)
  have hc : Continuous c := by fun_prop
  have c0 (x) : 0 ≤ c x := le_max_left _ _
  have c1 (x) : c x ≤ x₀ := max_le hx₀.pos.le (min_le_right _ _)
  have c2 (x) : c x * ‖act S.final‖ < 4 := (mul_le_mul_of_nonneg_right (c1 x) (norm_nonneg _)).trans_lt hx₀.fin
  let M (p : ℝ × ℝ) : Mt r := S.XX (c p.1) (j + 1) + part p.2 • (S.lamX (c p.1) j • S.aX (c p.1) j)
  have hM : Continuous M := by
    refine ((S.XX_cont (j + 1)).comp (hc.comp continuous_fst)).add ((part_continuous.comp continuous_snd).smul ?_)
    exact ((S.lamX_cont j).comp (hc.comp continuous_fst)).smul ((S.aX_cont j).comp (hc.comp continuous_fst))
  have hMp (p) : (M p).PosDef := by
    refine (XX_pos (c0 _) (c2 _) _).add_posSemidef (((S.aX_psd _ j).smul ?_).smul (part_nonneg _))
    have := S.nonneg j; have := c0 p.1; unfold lamX; positivity
  have hF : Continuous (Function.uncurry fun x t => ((M (x, t))⁻¹ * S.aX (c x) j).trace) :=
    ((cont_inv hM hMp).matrix_mul ((S.aX_cont j).comp (hc.comp continuous_fst))).matrix_trace
  have hI := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF 0 1 (μ := volume)).tendsto 0
  have e (x : ℝ) : ∫ t in (0:ℝ)..1, ((M (x, t))⁻¹ * S.aX (c x) j).trace = S.spendX (c x) j := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [M, part_of_mem ht.1 ht.2]
  simp only [e] at hI
  have h0 : c 0 = 0 := by simp [c, hx₀.pos.le]
  rw [h0, S.spendX_zero hj] at hI
  refine (hI.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hx₀.pos] with x hx
  have : c x = x := by simp [c, hx.1.le, hx.2.le]
  rw [this]

/-- The cost of the approximating paths. -/
theorem path_cost_tendsto : Tendsto (fun x => x * (r * Real.log x + Real.log (S.CX x).det) + ∑ j ∈ Finset.range S.m, S.spendX x j)
    (𝓝[>] 0) (𝓝 S.budget) := by
  have h1 : Tendsto (fun x : ℝ => x * (r * Real.log x + Real.log (S.CX x).det)) (𝓝[>] 0) (𝓝 0) := by
    have a1 : Tendsto (fun x : ℝ => r * (x * Real.log x)) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun x : ℝ => (r:ℝ) * (x * Real.log x) := continuous_const.mul Real.continuous_mul_log
      simpa using h.tendsto 0
    have a2 : Tendsto (fun x : ℝ => x * Real.log (S.CX x).det) (𝓝 0) (𝓝 0) := by
      have h : S.CX 0 = S.final := by simp [CX]
      have b := (S.CX_cont.matrix_det.tendsto 0).log (by rw [h]; exact S.pos.det_pos.ne')
      have := (tendsto_id (α := ℝ) (x := 𝓝 0)).mul b
      simpa using this
    have a3 := a1.add a2
    rw [add_zero] at a3
    exact (a3.mono_left nhdsWithin_le_nhds).congr fun x => by ring
  have h2 := h1.add (tendsto_finsetSum (Finset.range S.m) fun j hj => S.spendX_tendsto (Finset.mem_range.mp hj))
  rwa [zero_add] at h2
end Limit
end Sched
end Projection.Law
#print axioms Projection.Law.Path.A_nonneg
#print axioms Projection.Law.Sched.Small.path_cost
#print axioms Projection.Law.Sched.path_cost_tendsto
