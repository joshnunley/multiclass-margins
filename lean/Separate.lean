import LowerRes
import Mathlib.Analysis.LocallyConvex.Separation
/-! Separation of a family of matrices. A convex set of tuples that stays away from given bounds
is separated from them by positive semidefinite weights. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The entries of a positive semidefinite matrix are at most its trace. -/
theorem entry_le {M : Mt r} (hM : M.PosSemidef) (a b : Fin r) : |M a b| ≤ M.trace := by
  obtain ⟨q, h1, h2⟩ := sq_tilt hM
  have hs (i j : Fin r) : q j i = q i j := by simpa using h1.apply i j
  have hd (i : Fin r) : M i i = ∑ j, q i j ^ 2 := by
    rw [← h2, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hs i j, sq]
  have ht (i : Fin r) : M i i ≤ M.trace := Finset.single_le_sum (f := fun i => M i i) (fun i _ => hM.diag_nonneg) (Finset.mem_univ i)
  have e : M a b = ∑ j, q a j * q b j := by
    rw [← h2, Matrix.mul_apply]; exact Finset.sum_congr rfl fun j _ => by rw [hs b j]
  have h3 : |M a b| ≤ (M a a + M b b) / 2 := by
    rw [e, hd a, hd b, ← Finset.sum_add_distrib, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q a j + q b j), sq_nonneg (q a j - q b j)]
  linarith [ht a, ht b]

/-- A small change of a matrix changes its traces against positive semidefinite matrices little. -/
theorem trace_small {M E : Mt r} (hM : M.PosSemidef) {κ : ℝ} (h : ∀ a b, |E a b| ≤ κ) : |(M * E).trace| ≤ r ^ 2 * κ * M.trace := by
  have h1 : (M * E).trace = ∑ a, ∑ b, M a b * E b a := by simp [Matrix.trace, Matrix.mul_apply]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 (a) (_ : a ∈ (Finset.univ : Finset (Fin r))) : |∑ b, M a b * E b a| ≤ ∑ _b : Fin r, κ * M.trace := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul (h b a) (entry_le hM a b) (abs_nonneg _) ((abs_nonneg _).trans (h b a))
  refine (Finset.sum_le_sum h2).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Two symmetric positive forms are compared by their traces against positive semidefinite matrices. -/
def Below (A B : Mt r) : Prop := ∀ M : Mt r, M.PosSemidef → (M * A).trace ≤ (M * B).trace

section Tuple
variable {ι : Type*} [Fintype ι]

/-- A linear functional on tuples of matrices is a sum of traces. -/
theorem tuple_rep [DecidableEq ι] (f : (ι → Fin r → Fin r → ℝ) →ₗ[ℝ] ℝ) : ∃ W : ι → Mt r, ∀ X, f X = ∑ i, (W i * Matrix.of (X i)).trace := by
  refine ⟨fun i => Matrix.of fun b a => f (Pi.single i (Pi.single a (Pi.single b 1))), fun X => ?_⟩
  have e : X = ∑ i, ∑ a, ∑ b, X i a b • (Pi.single i (Pi.single a (Pi.single b 1)) : ι → Fin r → Fin r → ℝ) := by
    funext i a b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single a, Finset.sum_eq_single b]
    · simp
    · intro c _ hc; simp [Pi.single_eq_of_ne (Ne.symm hc)]
    · simp
    · intro c _ hc; simp [Pi.single_eq_of_ne (Ne.symm hc)]
    · simp
    · intro c _ hc; simp [Pi.single_eq_of_ne (Ne.symm hc)]
    · simp
  conv_lhs => rw [e]
  simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- **Separation.** If no tuple of a convex family is below `b` up to `η`, some weights show it. -/
theorem separate {T : Set (ι → Mt r)} (hne : T.Nonempty) (hs : ∀ X ∈ T, ∀ i, (X i).IsHermitian)
    (hc : ∀ X ∈ T, ∀ Y ∈ T, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → ∃ Z ∈ T, ∀ i, Below (Z i) ((1 - q) • X i + q • Y i))
    {b : ι → Mt r} (hb : ∀ i, (b i).IsHermitian) {η : ℝ} (hη : 0 < η) (hno : ¬ ∃ X ∈ T, ∀ i, Below (X i) (b i + η • 1)) :
    ∃ V : ι → Mt r, (∀ i, (V i).PosSemidef) ∧ 0 < ∑ i, (V i).trace ∧
      ∀ X ∈ T, ∑ i, (V i * b i).trace + η / 2 * ∑ i, (V i).trace < ∑ i, (V i * X i).trace := by
  classical
  let A : Set (ι → Fin r → Fin r → ℝ) := {Z | ∃ X ∈ T, ∀ i, Below (X i) (Matrix.of (Z i))}
  let κ : ℝ := η / 2 / (r ^ 2 + 1)
  have hκ : 0 < κ := by positivity
  have hκ1 : (r:ℝ) ^ 2 * κ ≤ η / 2 := by
    have : κ * (r ^ 2 + 1) = η / 2 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  let U : Set (ι → Fin r → Fin r → ℝ) := Metric.ball 0 κ
  have hA : Convex ℝ A := by
    rw [convex_iff_forall_pos]
    rintro X ⟨X', hX', hX⟩ Y ⟨Y', hY', hY⟩ p q hp hq hpq
    obtain ⟨Z, hZ, h⟩ := hc X' hX' Y' hY' q hq.le (by linarith)
    have hp' : 1 - q = p := by linarith
    refine ⟨Z, hZ, fun i M hM => (h i M hM).trans ?_⟩
    have h1 := mul_le_mul_of_nonneg_left (hX i M hM) hp.le
    have h2 := mul_le_mul_of_nonneg_left (hY i M hM) hq.le
    have e : Matrix.of ((p • X + q • Y) i) = p • Matrix.of (X i) + q • Matrix.of (Y i) := rfl
    rw [e, hp']
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    linarith
  have hx : (fun i => (b i + (η / 2) • 1 : Mt r)) ∉ A + U := by
    rintro ⟨Z, ⟨X, hX, h⟩, E, hE, he⟩
    refine hno ⟨X, hX, fun i M hM => (h i M hM).trans ?_⟩
    have hE' (a c : Fin r) : |E i a c| ≤ κ := by
      have h1 : ‖E‖ < κ := by simpa [U] using hE
      exact ((norm_le_pi_norm (E i a) c).trans ((norm_le_pi_norm (E i) a).trans (norm_le_pi_norm E i))).trans h1.le
    have h2 : Matrix.of (Z i) = b i + (η / 2) • 1 - Matrix.of (E i) := by
      rw [eq_sub_iff_add_eq]; exact congrFun he i
    have h3 := (abs_le.mp (trace_small hM (E := Matrix.of (E i)) hE')).1
    have h4 : (r:ℝ) ^ 2 * κ * M.trace ≤ η / 2 * M.trace := mul_le_mul_of_nonneg_right hκ1 hM.trace_nonneg
    rw [h2]
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    linarith
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point (hA.add (convex_ball 0 κ)) (Metric.isOpen_ball.add_left) hx
  obtain ⟨W, hW⟩ := tuple_rep (-(f : (ι → Fin r → Fin r → ℝ) →ₗ[ℝ] ℝ))
  have hW' (X) : ∑ i, (W i * Matrix.of (X i)).trace = -f X := (hW X).symm
  let V (i : ι) : Mt r := (2⁻¹ : ℝ) • (W i + (W i)ᵀ)
  have hV (i) {Y : Mt r} (hY : Y.IsHermitian) : (V i * Y).trace = (W i * Y).trace := by
    have h1 : Yᵀ = Y := by rw [← conjTranspose_eq_transpose_of_trivial]; exact hY
    have h2 : ((W i)ᵀ * Y).trace = (W i * Y).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose, h1, Matrix.trace_mul_comm]
    simp only [V, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add, h2, smul_eq_mul]; ring
  have hlt (Z) (hZ : Z ∈ A) : ∑ i, (V i * (b i + (η / 2) • 1)).trace < ∑ i, (W i * Matrix.of (Z i)).trace := by
    have h1 := hf Z ⟨Z, hZ, 0, Metric.mem_ball_self hκ, add_zero Z⟩
    have h2 : ∑ i, (V i * (b i + (η / 2) • 1)).trace = -f fun i => (b i + (η / 2) • 1 : Mt r) :=
      (Finset.sum_congr rfl fun i _ => hV i ((hb i).add (by simp [Matrix.IsHermitian]))).trans (hW' fun i => (b i + (η / 2) • 1 : Mt r))
    rw [hW', h2]; linarith
  have hTA (X) (hX : X ∈ T) : X ∈ A := ⟨X, hX, fun i M _ => le_rfl⟩
  obtain ⟨X₀, hX₀⟩ := hne
  have hpsd (i) : (V i).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · simp only [V, Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add, transpose_transpose, add_comm]
    have hR : (vecMulVec x x).IsHermitian := by
      simp [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_vecMulVec]
    have e1 : star x ⬝ᵥ V i *ᵥ x = (W i * vecMulVec x x).trace := by
      rw [← hV i hR, Matrix.trace_mul_comm, vecMulVec_mul, trace_vecMulVec, star_trivial, dotProduct_mulVec, dotProduct_comm]
    rw [e1]
    by_contra! hneg
    set w := (W i * vecMulVec x x).trace
    set A₀ := ∑ i, (W i * Matrix.of (X₀ i)).trace
    set B₀ := ∑ i, (V i * (b i + (η / 2) • 1)).trace
    let c : ℝ := (|A₀ - B₀| + 1) / -w
    have hc0 : 0 < c := div_pos (by positivity) (by linarith)
    let Z : ι → Fin r → Fin r → ℝ := fun j => if j = i then (X₀ j + c • vecMulVec x x : Mt r) else X₀ j
    have eZ1 (j) (h : j = i) : Matrix.of (Z j) = X₀ j + c • vecMulVec x x := (if_pos h : Z j = _)
    have eZ2 (j) (h : j ≠ i) : Matrix.of (Z j) = X₀ j := (if_neg h : Z j = _)
    have hZ : Z ∈ A := by
      refine ⟨X₀, hX₀, fun j M hM => ?_⟩
      by_cases h : j = i
      · rw [eZ1 j h, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        refine le_add_of_nonneg_right (mul_nonneg hc0.le ?_)
        rw [Matrix.trace_mul_comm, vecMulVec_mul, trace_vecMulVec, ← dotProduct_comm, ← dotProduct_mulVec]
        simpa using hM.dotProduct_mulVec_nonneg x
      · rw [eZ2 j h]
    have h1 := hlt Z hZ
    have h2 : ∑ j, (W j * Matrix.of (Z j)).trace = A₀ + c * w := by
      have h3 (j) : (W j * Matrix.of (Z j)).trace = (W j * Matrix.of (X₀ j)).trace + if j = i then c * w else 0 := by
        by_cases h : j = i
        · rw [eZ1 j h, if_pos h, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, h]; rfl
        · rw [eZ2 j h, if_neg h, add_zero]; rfl
      simp_rw [h3]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]
    have h4 : c * w = -(|A₀ - B₀| + 1) := by simp only [c]; rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    rw [h2, h4] at h1
    linarith [le_abs_self (A₀ - B₀)]
  have hmain (X) (hX : X ∈ T) : ∑ i, (V i * b i).trace + η / 2 * ∑ i, (V i).trace < ∑ i, (V i * X i).trace := by
    have h1 := hlt X (hTA X hX)
    have h2 : ∑ i, (W i * Matrix.of (X i)).trace = ∑ i, (V i * X i).trace := Finset.sum_congr rfl fun i _ => (hV i (hs X hX i)).symm
    rw [h2] at h1
    simpa only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] using h1
  refine ⟨V, hpsd, ?_, hmain⟩
  have h0 : 0 ≤ ∑ i, (V i).trace := Finset.sum_nonneg fun i _ => (hpsd i).trace_nonneg
  refine lt_of_le_of_ne h0 fun he => ?_
  have h1 (i) : V i = 0 := (hpsd i).trace_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (hpsd i).trace_nonneg).mp he.symm i (Finset.mem_univ i))
  have h2 := hmain X₀ hX₀
  simp [h1] at h2
end Tuple
end Multi
#print axioms Multi.separate
