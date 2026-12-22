import Pursuit.Summit
import Pursuit.UpperBound
/-! **The Gaussian integral over a new coordinate in the limit.** Along finer and finer trees the value
of the integral is at least the entropy term of the formula at the limit path, up to an error that is
exponentially small in the cutoff. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Clock Projection.Clock.Bulk
open Projection.Pressure.Direct (Bp source spin)

section algebra
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The log determinant is monotone. -/
theorem logdet_mono {A B : Mat r} (hA : A.PosDef) (h : A ≤ B) : Real.log A.det ≤ Real.log B.det := by
  have d : 0 ≤ B - A := sub_nonneg.mpr h
  have pd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (A + t • (B - A)).PosDef := hA.add_posSemidef ((nonneg_iff_posSemidef.mp d).smul ht.1)
  have e := Projection.Scale.price_line pd
  have p : 0 ≤ ∫ t in (0:ℝ)..1, ((A + t • (B - A))⁻¹ * (B - A)).trace := intervalIntegral.integral_nonneg zero_le_one fun t ht => by
    have i := (pd t ht).inv
    have q := trace_positive (nonneg_iff_posSemidef.mpr i.posSemidef) d
    have s : ((A + t • (B - A))⁻¹)ᵀ = (A + t • (B - A))⁻¹ := by
      have := i.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
    rwa [s] at q
  rw [e, add_sub_cancel] at p
  linarith

/-- Larger matrices have smaller inverses. -/
theorem inv_small {A B : Mat r} (hA : A.PosDef) (h : A ≤ B) : ‖B⁻¹‖ ≤ (A⁻¹).trace := by
  have d := inv_diff_nonneg hA (sub_nonneg.mpr h)
  have hB : B.PosDef := by
    have := hA.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)); rwa [add_sub_cancel] at this
  refine (norm_trace (nonneg_iff_posSemidef.mpr hB.inv.posSemidef)).trans ?_
  have t := (nonneg_iff_posSemidef.mp d).trace_nonneg
  rw [trace_sub] at t
  linarith

theorem inv_lim {ι : Type} {l : Filter ι} {f : ι → Mat r} {M : Mat r} (hM : M.PosDef) (hf : Tendsto f l (𝓝 M)) : Tendsto (fun i => (f i)⁻¹) l (𝓝 M⁻¹) := by
  have d : Tendsto (fun i => (f i).det) l (𝓝 M.det) := (continuous_id.matrix_det.tendsto M).comp hf
  have g : Tendsto (fun i => (f i).adjugate) l (𝓝 M.adjugate) := (continuous_id.matrix_adjugate.tendsto M).comp hf
  have e (A : Mat r) : A⁻¹ = A.det⁻¹ • A.adjugate := by rw [Matrix.inv_def, Ring.inverse_eq_inv]
  simp only [e]
  exact (d.inv₀ hM.det_pos.ne').smul g

theorem logdet_lim {ι : Type} {l : Filter ι} {f : ι → Mat r} {M : Mat r} (hM : M.PosDef) (hf : Tendsto f l (𝓝 M)) : Tendsto (fun i => Real.log (f i).det) l (𝓝 (Real.log M.det)) :=
  ((continuous_id.matrix_det.tendsto M).comp hf).log hM.det_pos.ne'

theorem dot_norm (M : Mat r) (x : r → ℝ) : |x ⬝ᵥ (M *ᵥ x)| ≤ ‖M‖ * ∑ β, x β ^ 2 := by
  have n := Matrix.l2_opNorm_mulVec M (WithLp.toLp 2 x)
  have i := abs_real_inner_le_norm (WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r) (WithLp.toLp 2 x)
  have e : inner ℝ (WithLp.toLp 2 (M *ᵥ x) : EuclideanSpace ℝ r) (WithLp.toLp 2 x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  have q : ∑ β, x β ^ 2 = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ r)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [e] at i
  rw [q, sq, ← mul_assoc]
  exact i.trans (mul_le_mul_of_nonneg_right n (norm_nonneg _))
end algebra

/-- A limit from below for integrals of nonnegative functions. -/
theorem fatou_low {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {g : X → ℝ} (hf : ∀ᶠ n in atTop, Integrable (f n) μ ∧ ∀ᵐ x ∂μ, 0 ≤ f n x) (h0 : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, ∫ x, g x ∂μ - ε ≤ ∫ x, f n x ∂μ := by
  by_cases hg : Integrable g μ
  · have t : Tendsto (fun n => ∫ x, min (f n x) (g x) ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg ?_
      · exact hf.mono fun n h => (h.1.inf hg).aestronglyMeasurable
      · refine hf.mono fun n h => ?_
        filter_upwards [h.2, h0] with x a b
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min a b)]; exact min_le_right _ _
      · filter_upwards [hl] with x a
        have := a.min (tendsto_const_nhds (x := g x))
        rwa [min_self] at this
    filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self _ hε)), hf] with n a h
    exact a.le.trans (integral_mono (h.1.inf hg) h.1 fun x => min_le_left _ _)
  · filter_upwards [hf] with n h
    rw [integral_undef hg]
    have := integral_nonneg_of_ae h.2
    linarith

/-- The cube has positive mass. -/
theorem cube_pos {r : Type} [Fintype r] {R : ℝ} (hR : 0 < R) : 0 < (gauss r).real (cube r R) := by
  have e : cube r R = Set.pi univ fun _ => Icc (-R) R := by
    ext z; simp only [cube, Set.mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies, mem_Icc, abs_le]
  refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
  rw [e, gauss, Measure.pi_pi]
  refine Finset.prod_ne_zero_iff.mpr fun i _ h => ?_
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
  rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at this
  linarith

/-- **Data for the integral over the new coordinate** along a sequence of trees. -/
structure Crown (r : Type) [Fintype r] [DecidableEq r] where
  k : ℕ → ℕ
  s : ∀ n, Fin (k n) → ℝ
  h0 : ∀ n i, 0 < s n i
  h1 : ∀ n i, s n i < 1
  hm : ∀ n, StrictMono (s n)
  near : Refine fun n => round (s n)
  a : ℝ → Mat r
  q : ℝ → Mat r
  L : Mat r
  y : Direct.Pair a q L
  am : Monotone a
  a0 : ∀ x, 0 ≤ a x
  K : ℝ
  aK : ∀ x, ‖a x‖ ≤ K
  A : ∀ n, Fin (k n + 1) → Mat r
  C : ∀ n, Fin (k n + 1) → Mat r
  hA : ∀ n, ∀ d ≤ k n, trail (A n) d = a (code (s n) d)
  hC : ∀ n, ∑ l, C n l * (C n l)ᵀ = 1
  lim : ∀ᵐ x ∂uniform, Tendsto (fun n => trail (C n) (passed (s n) x)) atTop (𝓝 (q x))
  Q : ℕ → Mat r
  hQ : ∀ n α β, Q n α β = trail (A n) (k n) α β - ((∫ x, (trail (A n) (passed (s n) x) * trail (C n) (passed (s n) x)) α β ∂uniform) +
    ∫ x, (trail (C n) (passed (s n) x) * trail (A n) (passed (s n) x)) α β ∂uniform) / 2

theorem trail_norm {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (d : ℕ) : 0 ≤ trail C d ∧ ‖trail C d‖ ≤ 1 := by
  have p (l : Fin (k + 1)) : 0 ≤ C l * (C l)ᵀ := by
    rw [nonneg_iff_posSemidef, ← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_self_mul_conjTranspose _
  have a : 0 ≤ trail C d := Finset.sum_nonneg fun l _ => by split_ifs; exacts [p l, le_rfl]
  refine ⟨a, Direct.contraction a ?_⟩
  rw [← hC]
  exact Finset.sum_le_sum fun l _ => by split_ifs; exacts [le_rfl, p l]

namespace Crown
variable {r : Type} [Fintype r] [DecidableEq r] (S : Crown r)

/-- The path on the tree. -/
def b (n : ℕ) (x : ℝ) : Mat r := S.a (round (S.s n) x)
/-- The covariance on the tree. -/
def c (n : ℕ) (x : ℝ) : Mat r := trail (S.C n) (passed (S.s n) x)

theorem fits (n : ℕ) : Fits (S.s n) (S.b n) := ⟨S.h0 n, S.h1 n, S.hm n, fun x _ => by
  rw [b, b, round, round, passed_code (S.h0 n) (S.hm n) (passed_le _ _)]⟩

theorem b_code (n : ℕ) {d : ℕ} (hd : d ≤ S.k n) : S.b n (code (S.s n) d) = S.a (code (S.s n) d) := by rw [b, (S.fits n).round_code hd]
theorem b_trail (n : ℕ) (x : ℝ) : trail (S.A n) (passed (S.s n) x) = S.b n x := S.hA n _ (passed_le _ _)
theorem b_mono (n : ℕ) : Monotone (S.b n) := fun _ _ h => S.am (round_mono (S.h0 n) (S.hm n) h)

theorem step_meas {F : ℕ → Mat r} (n : ℕ) : StronglyMeasurable fun x => F (passed (S.s n) x) := StronglyMeasurable.of_discrete.comp_measurable (passed_mono (S.s n)).measurable
theorem b_meas (n : ℕ) : StronglyMeasurable (S.b n) := S.step_meas (F := fun d => S.a (code (S.s n) d)) n
theorem c_meas (n : ℕ) : StronglyMeasurable (S.c n) := S.step_meas (F := trail (S.C n)) n

theorem b_lim : ∀ᵐ x ∂uniform, Tendsto (fun n => S.b n x) atTop (𝓝 (S.a x)) := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat r) := inferInstance
  filter_upwards [path_cont S.am S.a0, inside] with x h1 h2
  exact h1.tendsto.comp (S.near.shrink x h2)

theorem K0 : 0 ≤ S.K := (norm_nonneg _).trans (S.aK 0)
theorem bc_le (n : ℕ) (x : ℝ) : ‖S.b n x * S.c n x‖ ≤ S.K ∧ ‖S.c n x * S.b n x‖ ≤ S.K := by
  have h1 := S.aK (round (S.s n) x)
  have h2 := (trail_norm (S.hC n) (passed (S.s n) x)).2
  constructor
  · exact (norm_mul_le _ _).trans ((mul_le_mul h1 h2 (norm_nonneg _) S.K0).trans (mul_one _).le)
  · exact (norm_mul_le _ _).trans ((mul_le_mul h2 h1 (norm_nonneg _) zero_le_one).trans (one_mul _).le)

theorem bc_int (n : ℕ) : Integrable (fun x => S.b n x * S.c n x) uniform ∧ Integrable (fun x => S.c n x * S.b n x) uniform :=
  ⟨Integrable.of_bound ((S.b_meas n).mul (S.c_meas n)).aestronglyMeasurable S.K (Eventually.of_forall fun x => (S.bc_le n x).1),
    Integrable.of_bound ((S.c_meas n).mul (S.b_meas n)).aestronglyMeasurable S.K (Eventually.of_forall fun x => (S.bc_le n x).2)⟩

/-- The products of the two paths. -/
def cross (n : ℕ) : Mat r := (1 / 2 : ℝ) • (∫ x, S.b n x * S.c n x ∂uniform + ∫ x, S.c n x * S.b n x ∂uniform)

/-- The matrix at the root. -/
def base (n : ℕ) : Mat r := 1 + head (S.b n) 1 - S.cross n

theorem entry_int {f : ℝ → Mat r} (hf : Integrable f uniform) (α β : r) : (∫ x, f x ∂uniform) α β = ∫ x, f x α β ∂uniform := by
  let l : Mat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap { toFun := fun M => M α β, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (l.integral_comp_comm hf).symm

theorem flip_int {f : ℝ → Mat r} (hf : Integrable f uniform) : (∫ x, f x ∂uniform)ᵀ = ∫ x, (f x)ᵀ ∂uniform := by
  let l : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap { toFun := fun M => Mᵀ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  exact (l.integral_comp_comm hf).symm

/-- The matrix at the top. -/
theorem top_eq (n : ℕ) : 1 + S.Q n = Bp (S.b n) (S.base n) (code (S.s n) (S.k n)) := by
  rw [(S.fits n).bp_top, base]
  have e : S.Q n = S.b n (code (S.s n) (S.k n)) - S.cross n := by
    ext α β
    have h1 := entry_int (S.bc_int n).1 α β
    have h2 := entry_int (S.bc_int n).2 α β
    rw [S.hQ, S.hA n _ le_rfl, ← S.b_code n le_rfl]
    simp only [b_trail]
    change _ - ((∫ x, (S.b n x * S.c n x) α β ∂uniform) + ∫ x, (S.c n x * S.b n x) α β ∂uniform) / 2 = _
    rw [← h1, ← h2, cross, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [e]; abel

theorem head_lim : Tendsto (fun n => head (S.b n) 1) atTop (𝓝 (head S.a 1)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => S.K) (fun n => (S.b_meas n).aestronglyMeasurable) (integrable_const (μ := uniform) _) (fun n => Eventually.of_forall fun x => S.aK _) S.b_lim

theorem b_flip (n : ℕ) (x : ℝ) : (S.b n x)ᵀ = S.b n x := by
  have h := (nonneg_iff_posSemidef.mp (S.a0 (round (S.s n) x))).isHermitian.eq
  rwa [conjTranspose_eq_transpose_of_trivial] at h
theorem c_flip (n : ℕ) (x : ℝ) : (S.c n x)ᵀ = S.c n x := trail_flip _ _

theorem cross_flip (n : ℕ) : (S.cross n)ᵀ = S.cross n := by
  rw [cross, transpose_smul, transpose_add, flip_int (S.bc_int n).1, flip_int (S.bc_int n).2]
  simp only [transpose_mul, b_flip, c_flip]
  rw [add_comm]

theorem b_int (n : ℕ) : Integrable (S.b n) uniform := Integrable.of_bound (S.b_meas n).aestronglyMeasurable S.K (Eventually.of_forall fun _ => S.aK _)

theorem base_flip (n : ℕ) : (S.base n).IsHermitian := by
  have h : (head (S.b n) 1)ᵀ = head (S.b n) 1 := by
    have := flip_int (S.b_int n)
    simp only [b_flip] at this
    exact this
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, base, transpose_sub, transpose_add, transpose_one, h, cross_flip]

theorem base_lim : Tendsto S.base atTop (𝓝 S.L) := by
  have l1 : Tendsto (fun n => ∫ x, S.b n x * S.c n x ∂uniform) atTop (𝓝 (∫ x, S.a x * S.q x ∂uniform)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => S.K) (fun n => (S.bc_int n).1.aestronglyMeasurable) (integrable_const (μ := uniform) _) (fun n => Eventually.of_forall fun x => (S.bc_le n x).1) ?_
    filter_upwards [S.b_lim, S.lim] with x h1 h2
    exact h1.mul h2
  have l2 : Tendsto (fun n => ∫ x, S.c n x * S.b n x ∂uniform) atTop (𝓝 (∫ x, S.q x * S.a x ∂uniform)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => S.K) (fun n => (S.bc_int n).2.aestronglyMeasurable) (integrable_const (μ := uniform) _) (fun n => Eventually.of_forall fun x => (S.bc_le n x).2) ?_
    filter_upwards [S.b_lim, S.lim] with x h1 h2
    exact h2.mul h1
  have t := (S.head_lim.const_add 1).sub ((l1.add l2).const_smul (1 / 2 : ℝ))
  -- the limit
  have o := S.y.origin
  have o' : S.L = 1 - ∫ x, S.a x * S.q x ∂uniform + head S.a 1 := by
    rw [o]
    change 1 - head (S.a * S.q) 1 + head S.a 1 + (0:ℝ) • S.a 0 = _
    rw [zero_smul, add_zero]; rfl
  have qs : ∀ᵐ x ∂uniform, (S.q x)ᵀ = S.q x := by
    filter_upwards [S.lim] with x h
    have h' := (continuous_id.matrix_transpose.tendsto (S.q x)).comp h
    refine tendsto_nhds_unique h' (h.congr fun n => ?_)
    exact (trail_flip _ _).symm
  have ae (x : ℝ) : (S.a x)ᵀ = S.a x := by simpa using (nonneg_iff_posSemidef.mp (S.a0 x)).isHermitian.eq
  have iq : Integrable (fun x => S.a x * S.q x) uniform := (S.y.ha.times S.y.hq).int
  have ia : Integrable S.a uniform := S.y.ha.int
  have f1 : (∫ x, S.a x * S.q x ∂uniform)ᵀ = ∫ x, S.q x * S.a x ∂uniform := by
    rw [flip_int iq]
    refine integral_congr_ae (qs.mono fun x h => ?_)
    simp only [transpose_mul, h, ae]
  have f2 : (head S.a 1)ᵀ = head S.a 1 := by
    have := flip_int ia
    simp only [ae] at this
    exact this
  have ls : S.Lᵀ = S.L := by
    have := S.y.inv.1.isHermitian.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  have g : ∫ x, S.q x * S.a x ∂uniform = ∫ x, S.a x * S.q x ∂uniform := by
    have a := congrArg transpose o'
    rw [transpose_add, transpose_sub, transpose_one, f1, f2, ls, o'] at a
    have := add_right_cancel a
    exact (sub_right_injective this).symm
  have e : 1 + head S.a 1 - (1 / 2 : ℝ) • (∫ x, S.a x * S.q x ∂uniform + ∫ x, S.q x * S.a x ∂uniform) = S.L := by
    rw [g, ← two_smul ℝ (∫ x, S.a x * S.q x ∂uniform), smul_smul, o']
    norm_num
    abel
  rw [e] at t
  exact t

theorem bp_lim : ∀ᵐ x ∂uniform, Tendsto (fun n => Bp (S.b n) (S.base n) x) atTop (𝓝 (Bp S.a S.L x)) := by
  filter_upwards [S.b_lim, inside] with x h hx
  refine (S.base_lim.add (h.const_smul x)).sub ?_
  have sub : volume.restrict (Ioc 0 x) ≤ uniform := Measure.restrict_mono (Ioc_subset_Ioc_right hx.2.le) le_rfl
  refine tendsto_integral_of_dominated_convergence (fun _ => S.K) (fun n => (S.b_meas n).aestronglyMeasurable) (integrable_const _) (fun n => Eventually.of_forall fun x => S.aK _) ?_
  exact Measure.absolutelyContinuous_of_le sub |>.ae_le S.b_lim

theorem base_pos : ∀ᶠ n in atTop, (S.base n).PosDef := by
  obtain ⟨c, c0, h⟩ := posdef_near S.y.inv.1
  have t := (tendsto_iff_norm_sub_tendsto_zero.mp S.base_lim).eventually (gt_mem_nhds c0)
  filter_upwards [t] with n hn
  have := h (S.base n - S.L) ((S.base_flip n).sub S.y.inv.1.isHermitian) hn
  rwa [sub_add_cancel] at this

/-- The increments along the tree are positive. -/
theorem step_eq (n : ℕ) (i : Fin (S.k n)) : Bp (S.b n) (S.base n) (code (S.s n) (i + 1)) = Bp (S.b n) (S.base n) (code (S.s n) i) + S.s n i • (S.A n i.succ * (S.A n i.succ)ᵀ) := by
  rw [(S.fits n).bp_step, S.b_code n i.2, S.b_code n i.2.le, ← S.hA n _ i.2, ← S.hA n _ i.2.le, trail_succ (S.A n) i.2, add_sub_cancel_left]
  rfl

theorem outer_pos (M : Mat r) : 0 ≤ M * Mᵀ := by
  rw [nonneg_iff_posSemidef, ← conjTranspose_eq_transpose_of_trivial]; exact posSemidef_self_mul_conjTranspose _

theorem base_le (n d : ℕ) (hd : d ≤ S.k n) : S.base n ≤ Bp (S.b n) (S.base n) (code (S.s n) d) := by
  induction d with
  | zero => rw [show code (S.s n) 0 = 0 from rfl, bp_zero]
  | succ d ih =>
    rw [S.step_eq n ⟨d, hd⟩]
    exact (ih (by omega)).trans (le_add_of_nonneg_right (smul_nonneg (S.h0 n _).le (outer_pos _)))

theorem base_low (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : S.base n ≤ Bp (S.b n) (S.base n) x := by
  rw [(S.fits n).bp_round hx]; exact S.base_le n _ (passed_le _ _)

/-- The integrand of the entropy term. -/
def rate (n : ℕ) (x : ℝ) : ℝ := (Real.log (0 + Bp (S.b n) (S.base n) x).det - Real.log (0 + Bp (S.b n) (S.base n) 0).det) / x ^ 2

theorem rate_ok : ∀ᶠ n in atTop, Integrable (S.rate n) uniform ∧ ∀ᵐ x ∂uniform, 0 ≤ S.rate n x := by
  filter_upwards [S.base_pos] with n h
  constructor
  · have ii (i : Fin (S.k n)) : Integrable (fun x : ℝ => (Real.log (0 + Bp (S.b n) (S.base n) (code (S.s n) (i + 1))).det - Real.log (0 + Bp (S.b n) (S.base n) (code (S.s n) i)).det) * ((if S.s n i ≤ x then (1:ℝ) else 0) / x ^ 2)) uniform :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (Projection.Law.Path.tail_int (S.h0 n i) (S.h1 n i).le).1).const_mul _
    refine (integrable_finsetSum Finset.univ fun i _ => ii i).congr ?_
    filter_upwards [inside] with x hx
    have e := round_split (S.hm n) (fun x => Real.log (0 + Bp (S.b n) (S.base n) x).det) x
    rw [rate, (S.fits n).bp_round hx, e, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  · filter_upwards [inside] with x hx
    refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg x)
    rw [zero_add, zero_add, bp_zero]
    exact logdet_mono h (S.base_low n hx)

theorem rate_lim : ∀ᵐ x ∂uniform, Tendsto (fun n => S.rate n x) atTop (𝓝 ((Real.log (Bp S.a S.L x).det - Real.log S.L.det) / x ^ 2)) := by
  filter_upwards [S.bp_lim, inside] with x h hx
  have p : (Bp S.a S.L x).PosDef := by
    have := S.y.inv.1.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (S.y.upper hx)))
    rwa [add_sub_cancel] at this
  have t := ((logdet_lim p h).sub (logdet_lim S.y.inv.1 S.base_lim)).div_const (x ^ 2)
  refine t.congr fun n => ?_
  rw [rate, zero_add, zero_add, bp_zero]

/-- The main term at the limit. -/
theorem spin_eq : (-Real.log S.L.det + (S.L⁻¹ * S.a 0).trace + ∫ x, (Real.log (Bp S.a S.L x).det - Real.log S.L.det) / x ^ 2 ∂uniform) / 2 = spin S.q := by
  have c := S.y.cost
  have t := S.y.trace_origin
  rw [← c, source]
  linarith

theorem main_low {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, spin S.q - ε ≤ (-Real.log (S.base n).det + ((S.base n)⁻¹ * S.a 0).trace + ∫ x, S.rate n x ∂uniform) / 2 := by
  have pL := S.y.inv.1
  have l1 := logdet_lim pL S.base_lim
  have l2 : Tendsto (fun n => ((S.base n)⁻¹ * S.a 0).trace) atTop (𝓝 (S.L⁻¹ * S.a 0).trace) :=
    (continuous_id.matrix_trace.tendsto _).comp ((inv_lim pL S.base_lim).mul_const _)
  have g0 : ∀ᵐ x ∂uniform, 0 ≤ (Real.log (Bp S.a S.L x).det - Real.log S.L.det) / x ^ 2 := by
    filter_upwards [inside] with x hx
    exact div_nonneg (sub_nonneg.mpr (logdet_mono pL (S.y.upper hx))) (sq_nonneg x)
  have f := fatou_low S.rate_ok g0 S.rate_lim (half_pos hε)
  have t := (l1.neg.add l2).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))
  filter_upwards [f, t] with n h1 h2
  rw [← S.spin_eq]
  linarith

theorem Q_le (n : ℕ) : ‖S.Q n‖ ≤ 2 * S.K ∧ ‖1 + S.Q n‖ ≤ 1 + 2 * S.K := by
  have h1 : S.Q n = S.b n (code (S.s n) (S.k n)) - S.cross n := by
    have t := S.top_eq n
    rw [(S.fits n).bp_top, base] at t
    have : S.Q n = (1 + S.Q n) - 1 := by abel
    rw [this, t]; abel
  have c : ‖S.cross n‖ ≤ S.K := by
    have i1 : ‖∫ x, S.b n x * S.c n x ∂uniform‖ ≤ S.K := by
      have := norm_integral_le_of_norm_le_const (μ := uniform) (f := fun x => S.b n x * S.c n x) (Eventually.of_forall fun x => (S.bc_le n x).1)
      simpa using this
    have i2 : ‖∫ x, S.c n x * S.b n x ∂uniform‖ ≤ S.K := by
      have := norm_integral_le_of_norm_le_const (μ := uniform) (f := fun x => S.c n x * S.b n x) (Eventually.of_forall fun x => (S.bc_le n x).2)
      simpa using this
    rw [cross, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have := norm_add_le (∫ x, S.b n x * S.c n x ∂uniform) (∫ x, S.c n x * S.b n x ∂uniform)
    linarith
  have q : ‖S.Q n‖ ≤ 2 * S.K := by
    rw [h1]
    have := norm_sub_le (S.b n (code (S.s n) (S.k n))) (S.cross n)
    have := S.aK (round (S.s n) (code (S.s n) (S.k n)))
    change ‖S.b n _‖ ≤ _ at this
    linarith
  refine ⟨q, (norm_add_le _ _).trans ?_⟩
  have o : ‖(1 : Mat r)‖ ≤ 1 := Direct.contraction zero_le_one le_rfl
  linarith

/-- **The integral over the new coordinate from below.** The error is uniform in the trees and exponentially small in the cutoff. -/
theorem low [Nonempty r] : ∃ κ : ℝ, ∀ ε > 0, ∀ R : ℝ, 1 ≤ R → ∀ᶠ n in atTop,
    spin S.q - ε - κ * Real.exp (-R) ≤ ∫ y, root (gauss r) (S.s n) (boxed r R) (lode (S.A n) (S.Q n) R) y ∂gauss r := by
  have pL := S.y.inv.1
  set g : ℝ := (S.L⁻¹).trace + 1 with hg
  set l : ℝ := |Real.log S.L.det| + 1 + Fintype.card r * |Real.log (1 + 2 * S.K)| with hl
  refine ⟨(Real.exp (g / 2) * (2 + 4 * Fintype.card r * (l + (1 + 2 * S.K) + 2 * S.K * Fintype.card r - Real.log ((gauss r).real (cube r 1))))) * (2 * Fintype.card r * Real.exp (2 * (g ^ 2 * (Fintype.card r * S.K)))), fun ε hε R hR => ?_⟩
  have K0 := S.K0
  have e1 : ∀ᶠ n in atTop, ((S.base n)⁻¹).trace ≤ g :=
    (((continuous_id.matrix_trace.tendsto _).comp (inv_lim pL S.base_lim)).eventually (gt_mem_nhds (lt_add_one _))).mono fun n h => le_of_lt h
  have e2 : ∀ᶠ n in atTop, -(|Real.log S.L.det| + 1) ≤ Real.log (S.base n).det :=
    ((logdet_lim pL S.base_lim).eventually (lt_mem_nhds (show -(|Real.log S.L.det| + 1) < Real.log S.L.det by have := neg_abs_le (Real.log S.L.det); linarith))).mono fun n h => le_of_lt h
  filter_upwards [S.main_low hε, S.base_pos, e1, e2] with n hm hp h1 h2
  let D : Fin (S.k n + 1) → Mat r := fun i => Bp (S.b n) (S.base n) (code (S.s n) i)
  have D0 : D 0 = S.base n := bp_zero
  have pD (i) : S.base n ≤ D i := S.base_le n i (Nat.lt_succ_iff.mp i.2)
  have top : D (Fin.last (S.k n)) = 1 + S.Q n := (S.top_eq n).symm
  have pQ : (1 + S.Q n).PosDef := by
    have := hp.add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr (pD (Fin.last _))))
    rwa [add_sub_cancel, top] at this
  have cap : 1 + S.Q n ≤ (1 + 2 * S.K) • (1 : Mat r) :=
    (symm_le pQ.isHermitian).trans (smul_le_smul_of_nonneg_right (S.Q_le n).2 zero_le_one)
  have b0 : |Real.log (1 + S.Q n).det| ≤ l := by
    have u := logdet_mono pQ cap
    rw [det_smul, det_one, mul_one, Real.log_pow] at u
    have w := logdet_mono hp (pD (Fin.last _))
    rw [top] at w
    have a1 := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (1 + 2 * S.K))) (Nat.cast_nonneg (α := ℝ) (Fintype.card r))
    have a2 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card r)) (abs_nonneg (Real.log (1 + 2 * S.K)))
    have a3 := abs_nonneg (Real.log S.L.det)
    rw [abs_le, hl]
    constructor <;> linarith
  have b2 (x : r → ℝ) : x ⬝ᵥ ((1 + S.Q n) *ᵥ x) ≤ (1 + 2 * S.K) * ∑ β, x β ^ 2 :=
    (le_abs_self _).trans ((dot_norm _ x).trans (mul_le_mul_of_nonneg_right (S.Q_le n).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  have bq (z : r → ℝ) (hz : z ∈ cube r 1) : z ⬝ᵥ (S.Q n *ᵥ z) ≤ 2 * S.K * Fintype.card r := by
    refine (le_abs_self _).trans ((dot_norm _ z).trans (mul_le_mul (S.Q_le n).1 ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith)))
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun β _ => ?_).trans (by simp)
    exact (sq_le_one_iff_abs_le_one _).mpr (hz β)
  have hv : ∑ i, (S.A n i * (S.A n i)ᵀ).trace ≤ Fintype.card r * S.K := by
    rw [← trace_sum, ← trail_top, S.hA n _ le_rfl]
    exact (le_abs_self _).trans ((trace_le _).trans (mul_le_mul_of_nonneg_left (S.aK _) (Nat.cast_nonneg _)))
  have m := summit_low (S.h0 n) (S.A n) (D := D) (by rw [D0]; exact hp) (fun i => S.step_eq n i) top (fun i => (inv_small hp (pD i)).trans h1) hv hR b0 b2 (by linarith)
    (mul_nonneg (by linarith) (Nat.cast_nonneg _)) bq (cube_pos (r := r) one_pos)
  refine le_trans ?_ m
  have sum := (S.fits n).sum (L := S.base n) 0
  have a0 : S.A n 0 * (S.A n 0)ᵀ = S.a 0 := by rw [← trail_first, S.hA n 0 (Nat.zero_le _)]; rfl
  have sum' : ∑ i : Fin (S.k n), (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / S.s n i = ∫ x, S.rate n x ∂uniform + (Real.log (1 + S.Q n).det - Real.log (S.base n).det) := by
    rw [S.top_eq n]
    simp only [zero_add, bp_zero] at sum
    simp only [rate, zero_add, bp_zero]
    exact sum
  rw [sum', D0, a0]
  have fin : ∀ x y z w : ℝ, x * w * (y * z) = x * (y * z) * w := fun x y z w => by ring
  rw [fin _ (2 * (Fintype.card r : ℝ)) _ (Real.exp (-R))]
  linarith
end Crown
end Projection.Gibbs
#print axioms Projection.Gibbs.Crown.base_lim
#print axioms Projection.Gibbs.Crown.top_eq
#print axioms Projection.Gibbs.Crown.low
#print axioms Projection.Gibbs.fatou_low
