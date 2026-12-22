import Course
import Discrete
/-! Copying a traced law onto a path gives a displacement that meets the margin at a cost not much
larger than the budget, whatever the price. So the restricted threshold is at most the squared
ratio. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Rows gauss Schedule)
variable {r : ℕ}

section Bounds
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem second_herm (X : Ω → Ev r) : (second μ X).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, second, Matrix.of_apply, star_trivial]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

/-- Bounds in every direction bound the second moments. -/
theorem below_dot {X : Ω → Ev r} (hX : MemLp X 2 μ) {B : Mt r} (hB : B.IsHermitian)
    (h : ∀ a : Fin r → ℝ, ∫ ω, (a ⬝ᵥ ofLp (X ω)) ^ 2 ∂μ ≤ a ⬝ᵥ B *ᵥ a) : Below (second μ X) B := fun M hM => by
  have h1 : (B - second μ X).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (hB.sub (second_herm X)) fun a => ?_
    rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg]
    have h2 := h a
    rwa [dot_second hX, outer_trace] at h2
  have h2 := trace_mul_nonneg hM h1
  rw [Matrix.mul_sub, Matrix.trace_sub] at h2; linarith

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {C : Clock r} {ρ : Measure Θ} (Y : Flow C ρ μ)

/-- Any prediction from what is known bounds the residual. -/
theorem res_pred {X H : Ω → Ev r} (hX : MemLp X 2 μ) (hH : MemLp H 2 μ) {s : ℝ} (hm : Measurable[Y.F s] H) : Below (Y.res X s) (second μ (X - H)) := fun M hM => by
  have h1 : μ[H | Y.F s] = H := condExp_of_stronglyMeasurable (Y.F.le s) hm.stronglyMeasurable (hH.integrable one_le_two)
  have h2 : X - μ[X | Y.F s] =ᵐ[μ] (X - H) - μ[X - H | Y.F s] := by
    filter_upwards [condExp_sub (hX.integrable one_le_two) (hH.integrable one_le_two) (Y.F s)] with ω hω
    simp only [Pi.sub_apply] at hω ⊢
    rw [hω, h1]; abel
  rw [Flow.res, second_congr h2]
  exact res_le (Y.F.le s) (hX.sub hH) hM

theorem below_trans {A B D : Mt r} (h : Below A B) (h' : Below B D) : Below A D := fun M hM => (h M hM).trans (h' M hM)

theorem below_psd {A B : Mt r} (h : (B - A).PosSemidef) : Below A B := fun M hM => by
  have h2 := trace_mul_nonneg hM h
  rw [Matrix.mul_sub, Matrix.trace_sub] at h2; linarith

/-- The path stopped at a date costs at most the budget. -/
theorem stopped_size (P : Price r) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h1 : s₀ ≤ 1) (hC : C.S 0 = 0) (hB : MemLp (Y.B s₀) 2 μ) :
    size Y P (Y.B s₀) ≤ Real.sqrt (budget C P) := by
  have hz : μ.map (Y.B 0) = Measure.dirac 0 := by rw [Y.start_law, hC, gau_zero]
  have hz' : ∀ᵐ ω ∂μ, Y.B 0 ω = 0 := by
    have : ∀ᵐ x ∂(μ.map (Y.B 0)), x = 0 := by rw [hz]; simp
    exact ae_of_ae_map (B_meas Y le_rfl zero_le_one).aemeasurable this
  have hsec {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ s₀) : second μ (Y.B s₀ - Y.B s) = C.S s₀ - C.S s := by
    rw [second_map ((B_meas Y h0 h1).sub (B_meas Y hs0 (hs.trans h1))) (Y.law s s₀ hs0 hs h1), second_gau (C.mono s s₀ hs0 hs h1)]
  refine Real.sqrt_le_sqrt ?_
  have h2 := cost_dom Y P hB zero_le_one ?_ ?_
  · rwa [one_mul] at h2
  · intro M hM
    have h3 : second μ (Y.B s₀) = C.S s₀ := by
      have h4 : Y.B s₀ =ᵐ[μ] Y.B s₀ - Y.B 0 := by filter_upwards [hz'] with ω hω; simp [hω]
      rw [second_congr h4, hsec le_rfl h0, hC, sub_zero]
    rw [h3, one_mul, ← C.last]
    exact below_psd (C.mono s₀ 1 h0 h1 le_rfl) M hM
  · intro M hM s hs0 hs1
    rw [one_mul]
    rcases le_total s s₀ with h | h
    · have hBs : MemLp (Y.B s) 2 μ := by
        have := (hB.sub (diff_L Y hs0 h h1))
        simpa using this
      refine (res_pred Y hB hBs (Y.adapted s hs0 hs1) M hM).trans ?_
      rw [hsec hs0 h, ← C.last]
      refine below_psd ?_ M hM
      have e : C.S 1 - C.S s - (C.S s₀ - C.S s) = C.S 1 - C.S s₀ := by abel
      rw [e]; exact C.mono s₀ 1 h0 h1 le_rfl
    · refine (res_pred Y hB hB ((Y.adapted s₀ h0 h1).mono (Y.F.mono h) le_rfl) M hM).trans ?_
      have e : second μ (Y.B s₀ - Y.B s₀) = 0 := by rw [sub_self]; ext i j; simp [second]
      rw [e, Matrix.mul_zero, Matrix.trace_zero]
      refine trace_mul_nonneg hM ?_
      rw [← C.last]; exact C.mono s 1 hs0 hs1 le_rfl
end Bounds

/-! ### The clock of a traced law -/
section Track
variable {η : ℝ} {J : ℕ} {T : ℕ → Mt r}

/-- The covariances of the steps: the steps of the schedule, shrunk, then small equal steps. -/
def pace (η : ℝ) (J : ℕ) (T : ℕ → Mt r) (j : ℕ) : Mt r := if j < J then (1 - η) • (T (j + 2) - T (j + 1)) else (η / J) • 1

theorem pace_psd (h0 : 0 ≤ η) (h1 : η ≤ 1) (hT : Schedule (J + 1) T) : ∀ j < J + J, (pace η J T j).PosSemidef := fun j _ => by
  unfold pace; split_ifs with h
  · exact (hT.mono (j + 1) (by omega)).smul (by linarith)
  · exact PosSemidef.one.smul (by positivity)

theorem pace_sum (h1T : T 1 = 0) {k : ℕ} (hk : k ≤ J) : ∑ j ∈ Finset.range k, pace η J T j = (1 - η) • T (k + 1) := by
  have h : ∑ j ∈ Finset.range k, pace η J T j = ∑ j ∈ Finset.range k, ((1 - η) • T (j + 1 + 1) - (1 - η) • T (j + 1)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [pace, if_pos ((Finset.mem_range.mp hj).trans_le hk), smul_sub]
  rw [h, Finset.sum_range_sub (fun j => (1 - η) • T (j + 1)), zero_add, h1T, smul_zero, sub_zero]

theorem pace_all (hJ : 0 < J) (h1T : T 1 = 0) (hT : Schedule (J + 1) T) : ∑ j ∈ Finset.range (J + J), pace η J T j = 1 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  rw [Finset.sum_range_add, pace_sum h1T le_rfl, hT.one]
  have h : ∑ x ∈ Finset.range J, pace η J T (J + x) = ∑ x ∈ Finset.range J, (η / J) • (1 : Mt r) :=
    Finset.sum_congr rfl fun x _ => by rw [pace, if_neg (by omega)]
  rw [h, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hJ'.ne']
  module

/-- The clock on which a traced law is copied. -/
def track (h0 : 0 ≤ η) (h1 : η ≤ 1) (hJ : 0 < J) (h1T : T 1 = 0) (hT : Schedule (J + 1) T) : Clock r :=
  lineClock (J + J) (pace η J T) (pace_psd h0 h1 hT) (pace_all hJ h1T hT)

variable (h0 : 0 ≤ η) (h1 : η ≤ 1) (hJ : 0 < J) (h1T : T 1 = 0) (hT : Schedule (J + 1) T)

theorem track_at {k : ℕ} (hk : k ≤ J) : (track h0 h1 hJ h1T hT).S ((k:ℝ) / ((J + J : ℕ):ℝ)) = (1 - η) • T (k + 1) := by
  rw [track, lineClock_at (by omega) (by omega), pace_sum h1T hk]

theorem track_zero : (track h0 h1 hJ h1T hT).S 0 = 0 := by
  have h := track_at h0 h1 hJ h1T hT (Nat.zero_le J)
  rwa [Nat.cast_zero, zero_div, zero_add, h1T, smul_zero] at h

theorem half_eq (hJ : 0 < J) : ((J:ℕ):ℝ) / ((J + J : ℕ):ℝ) = 1 / 2 := by have := half_frac J 0 hJ; simpa using this

theorem track_half : (track h0 h1 hJ h1T hT).S (1 / 2) = (1 - η) • 1 := by
  rw [← half_eq hJ, track_at h0 h1 hJ h1T hT le_rfl, hT.one]

theorem track_step {k : ℕ} (hk : k < J + 1) : (track h0 h1 hJ h1T hT).step (J + J) k = Real.sqrt (1 - η) ^ 2 • (T (k + 1) - T k) := by
  rw [Real.sq_sqrt (by linarith)]
  cases k with
  | zero => rw [Clock.step, track_zero, h1T, hT.zero, sub_zero, smul_zero]
  | succ k => rw [Clock.step, track_at h0 h1 hJ h1T hT (by omega), track_at h0 h1 hJ h1T hT (by omega), smul_sub]
end Track
end Multi
#print axioms Multi.stopped_size
#print axioms Multi.track_step
