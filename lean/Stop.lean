import Charge
import Gauss
import Pursuit.Exists
/-! A Gaussian path stopped before it leaves a ball. The displacement from the end of the path to
the stopped point costs at most the probability of stopping times the budget, for every schedule
and price. Stopping takes place on a grid and the overshoot is clipped. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- The second moments of a centered Gaussian vector. -/
theorem second_gau {a : Mt r} (ha : a.PosSemidef) : second (gau a) (fun x => x) = a := by
  ext i j
  have h4 : cov[fun x : Ev r => x i, fun x => x j; gau a] = a i j := covariance_eval_multivariateGaussian (μ := 0) ha i j
  have hI : MemLp (fun x : Ev r => x) 2 (gau a) := IsGaussian.memLp_two_id
  rw [covariance_eq_sub (coord_memLp hI i) (coord_memLp hI j)] at h4
  have h5 (i : Fin r) : ∫ x : Ev r, x i ∂(gau a) = 0 := by
    have := (EuclideanSpace.proj i : Ev r →L[ℝ] ℝ).integral_comp_comm (μ := gau a) (φ := fun x => x) (hI.integrable one_le_two)
    rw [integral_id_multivariateGaussian, map_zero] at this
    exact this
  rw [h5, h5, mul_zero, sub_zero] at h4
  rw [← h4]; rfl

theorem second_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Ev r} (hX : Measurable X) {ν : Measure (Ev r)}
    (h : μ.map X = ν) : second μ X = second ν fun x => x := by
  ext i j
  rw [← h]
  exact (integral_map hX.aemeasurable (f := fun x : Ev r => x i * x j) (by fun_prop)).symm

section Steps
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independent Gaussian increments with predictable multipliers in the unit interval. -/
structure Steps (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (N : ℕ) (a : ℕ → Mt r) (g : ℕ → Ω → Ev r) (χ : ℕ → Ω → ℝ) : Prop where
  mono : Monotone G
  le : ∀ k, G k ≤ mΩ
  psd : ∀ k < N, (a k).PosSemidef
  gm : ∀ k < N, Measurable[G (k + 1)] (g k)
  gl : ∀ k < N, μ.map (g k) = gau (a k)
  gi : ∀ k < N, Indep (MeasurableSpace.comap (g k) inferInstance) (G k) μ
  cm : ∀ k < N, Measurable[G k] (χ k)
  c0 : ∀ k ω, 0 ≤ χ k ω
  c1 : ∀ k ω, χ k ω ≤ 1

variable {G : ℕ → MeasurableSpace Ω} {N : ℕ} {a : ℕ → Mt r} {g : ℕ → Ω → Ev r} {χ : ℕ → Ω → ℝ}

namespace Steps
variable (h : Steps μ G N a g χ)
include h

theorem meas {k : ℕ} (hk : k < N) : Measurable (g k) := (h.gm k hk).mono (h.le _) le_rfl
theorem cmeas {k : ℕ} (hk : k < N) : Measurable (χ k) := (h.cm k hk).mono (h.le _) le_rfl

theorem gL {k : ℕ} (hk : k < N) : MemLp (g k) 2 μ := by
  have h1 : MemLp id 2 (μ.map (g k)) := by rw [h.gl k hk]; exact IsGaussian.memLp_two_id
  exact h1.comp_of_map (h.meas hk).aemeasurable

/-- One multiplied increment. -/
theorem mL {k : ℕ} (hk : k < N) : MemLp (fun ω => χ k ω • g k ω) 2 μ := by
  refine (h.gL hk).mono ((h.cmeas hk).smul (h.meas hk)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.c0 k ω)]
  exact mul_le_of_le_one_left (norm_nonneg _) (h.c1 k ω)

theorem sumL {j k : ℕ} (hk : k ≤ N) : MemLp (fun ω => ∑ i ∈ Finset.Ico j k, χ i ω • g i ω) 2 μ :=
  memLp_finsetSum _ fun _ hi => h.mL ((Finset.mem_Ico.mp hi).2.trans_le hk)

theorem sum_meas {j k : ℕ} (hk : k ≤ N) : Measurable[G k] (fun ω => ∑ i ∈ Finset.Ico j k, χ i ω • g i ω) := by
  refine Projection.Law.sum_meas _ (fun i ω => χ i ω • g i ω) fun i hi => ?_
  have hi' := (Finset.mem_Ico.mp hi).2
  exact ((h.cm i (hi'.trans_le hk)).mono (h.mono hi'.le) le_rfl).smul ((h.gm i (hi'.trans_le hk)).mono (h.mono hi') le_rfl)

/-- An increment is orthogonal to everything known before it. -/
theorem orth {k : ℕ} (hk : k < N) {w : Ω → Ev r} (hw : Measurable[G k] w) (hw2 : MemLp w 2 μ) :
    ∫ ω, ⟪w ω, χ k ω • g k ω⟫ ∂μ = 0 := by
  have h1 := (fresh_int (h.le k) (hw.prodMk (h.cm k hk)) (h.meas hk) (h.gi k hk) (h.gl k hk)
    (Ψ := fun p : (Ev r × ℝ) × Ev r => ⟪p.1.1, p.1.2 • p.2⟫)
    (Continuous.stronglyMeasurable (by fun_prop)) (ip_int hw2 (h.mL hk))).1
  simp only at h1
  rw [h1]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun ω => ?_)
  have h2 : ∫ x, x ∂(gau (a k)) = 0 := integral_id_multivariateGaussian
  have h3 : Integrable (fun x : Ev r => x) (gau (a k)) := (IsGaussian.memLp_two_id (μ := gau (a k))).integrable one_le_two
  simp only [real_inner_smul_right, Pi.zero_apply]
  rw [integral_const_mul, integral_inner h3, h2, inner_zero_right, mul_zero]

theorem cond_step {k : ℕ} (hk : k < N) : μ[fun ω => χ k ω • g k ω | G k] =ᵐ[μ] 0 := by
  have h1 := cond_fresh (h.le k) (h.cm k hk) (h.meas hk) (h.gi k hk) (h.gl k hk) (Ψ := fun p : ℝ × Ev r => p.1 • p.2)
    (Continuous.stronglyMeasurable (by fun_prop)) ((h.mL hk).integrable one_le_two)
  refine h1.trans (Eventually.of_forall fun ω => ?_)
  have h2 : ∫ x, x ∂(gau (a k)) = 0 := integral_id_multivariateGaussian
  simp only [Pi.zero_apply]
  rw [integral_smul, h2, smul_zero]

/-- The prediction of a stopped sum keeps the known terms. -/
theorem cond_sum {j : ℕ} (hj : j ≤ N) : (fun ω => ∑ i ∈ Finset.Ico 0 N, χ i ω • g i ω) - μ[fun ω => ∑ i ∈ Finset.Ico 0 N, χ i ω • g i ω | G j] =ᵐ[μ]
    fun ω => ∑ i ∈ Finset.Ico j N, χ i ω • g i ω := by
  have e : (fun ω => ∑ i ∈ Finset.Ico 0 N, χ i ω • g i ω) =
      (fun ω => ∑ i ∈ Finset.Ico 0 j, χ i ω • g i ω) + fun ω => ∑ i ∈ Finset.Ico j N, χ i ω • g i ω := by
    funext ω; exact (Finset.sum_Ico_consecutive _ (Nat.zero_le j) hj).symm
  have h1 : μ[fun ω => ∑ i ∈ Finset.Ico j N, χ i ω • g i ω | G j] =ᵐ[μ] 0 := by
    have h2 : (fun ω => ∑ i ∈ Finset.Ico j N, χ i ω • g i ω) = ∑ i ∈ Finset.Ico j N, fun ω => χ i ω • g i ω := by
      funext ω; rw [Finset.sum_apply]
    rw [h2]
    refine (condExp_finsetSum (fun i hi => (h.mL (Finset.mem_Ico.mp hi).2).integrable one_le_two) (G j)).trans ?_
    have h3 : ∀ i ∈ Finset.Ico j N, μ[fun ω => χ i ω • g i ω | G j] =ᵐ[μ] 0 := fun i hi => by
      have hi' := Finset.mem_Ico.mp hi
      refine (condExp_condExp_of_le (h.mono hi'.1) (h.le i)).symm.trans ?_
      refine (condExp_congr_ae (h.cond_step hi'.2)).trans ?_
      rw [condExp_zero]
    have h4 := (Finset.eventually_all (Finset.Ico j N)).mpr h3
    filter_upwards [h4] with ω h5
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero h5
  have h0 := h.sumL (j := 0) hj
  have h3 := condExp_add (m := G j) (h0.integrable one_le_two) ((h.sumL (j := j) le_rfl).integrable one_le_two)
  have h4 : μ[fun ω => ∑ i ∈ Finset.Ico 0 j, χ i ω • g i ω | G j] = fun ω => ∑ i ∈ Finset.Ico 0 j, χ i ω • g i ω :=
    condExp_of_stronglyMeasurable (h.le j) (h.sum_meas hj).stronglyMeasurable (h0.integrable one_le_two)
  rw [e]
  filter_upwards [h3, h1] with ω h5 h6
  rw [Pi.sub_apply, h5, Pi.add_apply, Pi.add_apply, h6, h4, Pi.zero_apply, add_zero, add_sub_cancel_left]

theorem step_trace {k : ℕ} (hk : k < N) (M : Mt r) :
    (M * second μ fun ω => χ k ω • g k ω).trace = (∫ ω, χ k ω ^ 2 ∂μ) * (M * a k).trace := by
  rw [trace_second (h.mL hk)]
  have h1 := (fresh_int (h.le k) (h.cm k hk) (h.meas hk) (h.gi k hk) (h.gl k hk)
    (Ψ := fun p : ℝ × Ev r => ⟪p.1 • p.2, act M (p.1 • p.2)⟫)
    (Continuous.stronglyMeasurable (by fun_prop)) (ip_int (h.mL hk) (MemLp.act' (h.mL hk) M))).1
  simp only at h1
  rw [h1, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [map_smul, real_inner_smul_left, real_inner_smul_right]
  simp_rw [← mul_assoc]
  rw [integral_const_mul]
  have h2 : ∫ x, ⟪x, act M x⟫ ∂(gau (a k)) = (M * a k).trace := by
    have h3 := trace_second (μ := gau (a k)) (X := fun x => x) IsGaussian.memLp_two_id M
    rw [← h3, second_gau (h.psd k hk)]
  rw [h2]; ring

/-- The second moments of a stopped sum. -/
theorem trace_sum {M : Mt r} (hM : M.IsHermitian) {j : ℕ} : ∀ k, j ≤ k → k ≤ N →
    (M * second μ fun ω => ∑ i ∈ Finset.Ico j k, χ i ω • g i ω).trace = ∑ i ∈ Finset.Ico j k, (∫ ω, χ i ω ^ 2 ∂μ) * (M * a i).trace := by
  intro k hjk
  induction k, hjk using Nat.le_induction with
  | base =>
    intro _
    have h0 : second μ (fun ω => ∑ i ∈ Finset.Ico j j, χ i ω • g i ω) = 0 := by ext p q; simp [second]
    rw [h0]; simp
  | succ k hjk ih =>
    intro hk
    have hk' : k < N := hk
    rw [Finset.sum_Ico_succ_top hjk, ← ih hk'.le, ← h.step_trace hk' M]
    have e : (fun ω => ∑ i ∈ Finset.Ico j (k + 1), χ i ω • g i ω) =
        (fun ω => χ k ω • g k ω) + fun ω => ∑ i ∈ Finset.Ico j k, χ i ω • g i ω := by
      funext ω; rw [Pi.add_apply, Finset.sum_Ico_succ_top hjk, add_comm]
    rw [e, quad_add (h.mL hk') (h.sumL hk'.le) hM, add_comm]
    refine h.orth hk' ?_ (MemLp.act' (h.sumL hk'.le) M)
    exact (act M).continuous.measurable.comp (h.sum_meas hk'.le)
end Steps
end Steps
end Multi
#print axioms Multi.Steps.trace_sum
#print axioms Multi.Steps.cond_sum
