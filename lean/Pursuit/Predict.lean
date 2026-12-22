import Pursuit.Sched
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.L2Space
/-! Squared costs of a random vector through its successive predictions, and
the least cost of a representation by predictable controls. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

/-- Square matrices. -/
abbrev Mt (r : ℕ) := Matrix (Fin r) (Fin r) ℝ
/-- Euclidean vectors. -/
abbrev Ev (r : ℕ) := EuclideanSpace ℝ (Fin r)

section Abstract
variable {r : ℕ} {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- Matrices acting on a Hilbert space. -/
structure Acts (A : Mt r →ₗ[ℝ] 𝓗 →ₗ[ℝ] 𝓗) : Prop where
  one : ∀ x, A 1 x = x
  mul : ∀ M N x, A (M * N) x = A M (A N x)
  symm : ∀ M, M.IsHermitian → ∀ x y, ⟪A M x, y⟫ = ⟪x, A M y⟫

/-- Predictions of `X` in increasing subspaces. -/
structure Predicts (A : Mt r →ₗ[ℝ] 𝓗 →ₗ[ℝ] 𝓗) (N : ℕ) (U : ℕ → Submodule ℝ 𝓗) (X : 𝓗) (x : ℕ → 𝓗) : Prop where
  mono : Monotone U
  stable : ∀ k M, ∀ v ∈ U k, A M v ∈ U k
  mem : ∀ k, x k ∈ U k
  orth : ∀ k, ∀ w ∈ U k, ⟪w, X - x k⟫ = 0
  last : x N = X

/-- The sum of the later weights. -/
def tail (R : ℕ → Mt r) (N k : ℕ) : Mt r := ∑ i ∈ Finset.Ico k (N + 1), R i

theorem tail_step (R : ℕ → Mt r) {N k : ℕ} (h : k ≤ N) : tail R N k = R k + tail R N (k + 1) :=
  Finset.sum_eq_sum_Ico_succ_bot (by omega) _

/-- Cost of `X` at the prices `K`. -/
def gridCost (A : Mt r →ₗ[ℝ] 𝓗 →ₗ[ℝ] 𝓗) (K : ℕ → Mt r) (N : ℕ) (X : 𝓗) (x : ℕ → 𝓗) : ℝ :=
  ⟪X, A (K 0) X⟫ + ∑ j ∈ Finset.range N, ⟪X - x j, A (K (j + 1) - K j) (X - x j)⟫

/-- The martingale of multipliers. -/
def dual (A : Mt r →ₗ[ℝ] 𝓗 →ₗ[ℝ] 𝓗) (K : ℕ → Mt r) (x : ℕ → 𝓗) (k : ℕ) : 𝓗 :=
  A (K k) (x k) - ∑ j ∈ Finset.range k, A (K (j + 1) - K j) (x j)

variable {A : Mt r →ₗ[ℝ] 𝓗 →ₗ[ℝ] 𝓗} {N : ℕ} {U : ℕ → Submodule ℝ 𝓗} {X : 𝓗} {x : ℕ → 𝓗} {R K : ℕ → Mt r}

theorem dual_step (k : ℕ) : dual A K x (k + 1) - dual A K x k = A (K (k + 1)) (x (k + 1) - x k) := by
  rw [dual, dual, Finset.sum_range_succ, map_sub A, LinearMap.sub_apply, map_sub (A (K (k + 1)))]
  abel

theorem dual_mem (p : Predicts A N U X x) (k : ℕ) : dual A K x k ∈ U k :=
  (U k).sub_mem (p.stable _ _ _ (p.mem k)) ((U k).sum_mem fun j hj =>
    p.stable _ _ _ (p.mono (Finset.mem_range.mp hj).le (p.mem j)))

variable (hA : Acts A) (p : Predicts A N U X x) (hK : ∀ k, (K k).IsHermitian)
include hA p hK

theorem dual_mart {k j : ℕ} (h : k ≤ j) {w : 𝓗} (hw : w ∈ U k) : ⟪w, dual A K x j⟫ = ⟪w, dual A K x k⟫ := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [← ih, ← sub_eq_zero, ← inner_sub_right, dual_step, ← hA.symm _ (hK _)]
    have h1 := p.orth j _ (p.stable j (K (j + 1)) _ (p.mono hj hw))
    have h2 := p.orth (j + 1) _ (p.stable (j + 1) (K (j + 1)) _ (p.mono (hj.trans (Nat.le_succ j)) hw))
    rw [show x (j + 1) - x j = (X - x j) - (X - x (j + 1)) by abel, inner_sub_right, h1, h2, sub_zero]

theorem cost_eq : gridCost A K N X x = ⟪dual A K x N, X⟫ := by
  have h1 : dual A K x N = A (K 0) X + ∑ j ∈ Finset.range N, A (K (j + 1) - K j) (X - x j) := by
    have h2 : ∑ j ∈ Finset.range N, A (K (j + 1) - K j) X = A (K N) X - A (K 0) X := by
      have := Finset.sum_range_sub (fun j => A (K j) X) N
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [map_sub A]; rfl
    simp only [map_sub (A _), Finset.sum_sub_distrib]
    rw [h2, dual, p.last]; abel
  rw [h1, inner_add_left, sum_inner, gridCost, hA.symm _ (hK 0)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h3 := p.orth j _ (p.stable j (K (j + 1) - K j) _ (p.mem j))
  rw [hA.symm _ ((hK _).sub (hK _))] at *
  have h4 : ⟪X - x j, A (K (j + 1) - K j) (x j)⟫ = 0 := by rw [real_inner_comm]; rw [hA.symm _ ((hK _).sub (hK _))]; exact h3
  rw [map_sub (A _) X (x j), inner_sub_right, h4, sub_zero]

omit hK in
/-- The multipliers rebuild `X`. -/
theorem rebuild (hT : ∀ k ≤ N, IsUnit (tail R N k)) :
    ∑ i ∈ Finset.range (N + 1), A (R i) (dual A (fun k => (tail R N k)⁻¹) x i) = X := by
  set y := dual A (fun k => (tail R N k)⁻¹) x with hy
  have hinv {k : ℕ} (h : k ≤ N) (v : 𝓗) : A (tail R N k) (A (tail R N k)⁻¹ v) = v := by
    rw [← hA.mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hT k h)), hA.one]
  have key : ∀ k ≤ N, ∑ i ∈ Finset.range k, A (R i) (y i) = x k - A (tail R N k) (y k) := by
    intro k
    induction k with
    | zero => intro h; simp [hy, dual, hinv h]
    | succ k ih =>
      intro h
      have h1 : A (tail R N (k + 1)) (y (k + 1) - y k) = x (k + 1) - x k := by rw [hy, dual_step, hinv h]
      have h2 : A (tail R N k) (y k) = A (R k) (y k) + A (tail R N (k + 1)) (y k) := by
        rw [tail_step R (by omega : k ≤ N), map_add]; rfl
      rw [Finset.sum_range_succ, ih (by omega), h2]
      rw [map_sub] at h1
      have h3 : x (k + 1) = x k + (A (tail R N (k + 1)) (y (k + 1)) - A (tail R N (k + 1)) (y k)) := by rw [h1]; abel
      rw [h3]; abel
  rw [Finset.sum_range_succ, key N le_rfl, p.last]
  have : tail R N N = R N := by simp [tail]
  rw [this]; abel

/-- The multipliers have exactly the cost of `X`. -/
theorem dual_cost (hT : ∀ k ≤ N, IsUnit (tail R N k)) (hKT : K = fun k => (tail R N k)⁻¹) :
    ∑ i ∈ Finset.range (N + 1), ⟪dual A K x i, A (R i) (dual A K x i)⟫ = gridCost A K N X x := by
  rw [cost_eq hA p hK]
  conv_rhs => rw [← rebuild hA p hT, ← hKT, inner_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := dual_mart hA p hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (p.stable i (R i) _ (dual_mem (K := K) p i))
  rw [real_inner_comm, ← this, real_inner_comm]

/-- Every predictable representation costs at least as much. -/
theorem cost_le (hT : ∀ k ≤ N, IsUnit (tail R N k)) (hKT : K = fun k => (tail R N k)⁻¹)
    {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian) (hqq : ∀ k, q k * q k = R k) {w : ℕ → 𝓗} (hw : ∀ k, w k ∈ U k)
    (hX : X = ∑ i ∈ Finset.range (N + 1), A (q i) (w i)) :
    gridCost A K N X x ≤ ∑ i ∈ Finset.range (N + 1), ‖w i‖ ^ 2 := by
  have h1 := dual_cost hA p hK hT hKT
  have h2 : gridCost A K N X x = ∑ i ∈ Finset.range (N + 1), ⟪A (q i) (dual A K x i), w i⟫ := by
    rw [cost_eq hA p hK]
    conv_lhs => rw [hX, inner_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := dual_mart hA p hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (p.stable i (q i) _ (hw i))
    rw [hA.symm _ (hq i), real_inner_comm, this, real_inner_comm]
  have h3 : gridCost A K N X x ≤ ∑ i ∈ Finset.range (N + 1),
      (⟪dual A K x i, A (R i) (dual A K x i)⟫ / 2 + ‖w i‖ ^ 2 / 2) := by
    rw [h2]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← hqq i, hA.mul, ← hA.symm _ (hq i), real_inner_self_eq_norm_sq]
    have := real_inner_le_norm (A (q i) (dual A K x i)) (w i)
    nlinarith [sq_nonneg (‖A (q i) (dual A K x i)‖ - ‖w i‖)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h1] at h3
  linarith
end Abstract

section Square
variable {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Matrices act on square integrable vectors. -/
def actL (μ : Measure Ω) : Mt r →ₗ[ℝ] Lp (Ev r) 2 μ →ₗ[ℝ] Lp (Ev r) 2 μ where
  toFun M := ((act M).compLpL 2 μ : Lp (Ev r) 2 μ →ₗ[ℝ] Lp (Ev r) 2 μ)
  map_add' M N := by
    rw [act, map_add, ContinuousLinearMap.add_compLpL]; rfl
  map_smul' c M := by
    rw [act, map_smul, ContinuousLinearMap.smul_compLpL]; rfl

theorem actL_coe (M : Mt r) (x : Lp (Ev r) 2 μ) : actL μ M x =ᵐ[μ] fun ω => act M (x ω) :=
  ContinuousLinearMap.coeFn_compLpL _ _

theorem actL_acts : Acts (actL (r := r) μ) where
  one x := by
    ext1
    filter_upwards [actL_coe 1 x] with ω h
    rw [h, act, map_one]; rfl
  mul M N x := by
    ext1
    filter_upwards [actL_coe (M * N) x, actL_coe M (actL μ N x), actL_coe N x] with ω h1 h2 h3
    rw [h1, h2, h3, act_mul]
  symm M hM x y := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [actL_coe M x, actL_coe M y] with ω h1 h2
    rw [h1, h2, act_symm hM]

variable {X Y : Ω → Ev r}

theorem MemLp.act' (hX : MemLp X 2 μ) (M : Mt r) : MemLp (fun ω => act M (X ω)) 2 μ := (act M).comp_memLp' hX

theorem actL_toLp (hX : MemLp X 2 μ) (M : Mt r) : actL μ M (hX.toLp X) = (MemLp.act' hX M).toLp _ := by
  ext1
  filter_upwards [actL_coe M (hX.toLp X), hX.coeFn_toLp, (MemLp.act' hX M).coeFn_toLp] with ω h1 h2 h3
  rw [h1, h2, h3]

theorem inner_toLp (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : ⟪hX.toLp X, hY.toLp Y⟫ = ∫ ω, ⟪X ω, Y ω⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

theorem coord_memLp (hX : MemLp X 2 μ) (i : Fin r) : MemLp (fun ω => X ω i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX

theorem inner_act (M : Mt r) (x : Ev r) : ⟪x, act M x⟫ = ∑ i, ∑ j, M i j * (x j * x i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (act M x) i = ∑ j, M i j * x j := rfl
  rw [this]
  simp only [RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem trace_second (hX : MemLp X 2 μ) (M : Mt r) : (M * second μ X).trace = ∫ ω, ⟪X ω, act M (X ω)⟫ ∂μ := by
  simp_rw [inner_act]
  have hi (i j : Fin r) : Integrable (fun ω => M i j * (X ω j * X ω i)) μ :=
    ((coord_memLp hX j).integrable_mul (coord_memLp hX i)).const_mul _
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
end Square
end Projection.Law
#print axioms Projection.Law.cost_le
#print axioms Projection.Law.rebuild
#print axioms Projection.Law.trace_second
