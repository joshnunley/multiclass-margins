import Pursuit.Fit
import Mathlib.MeasureTheory.Constructions.UnitInterval
/-! Processes in discrete time with Gaussian increments, a mark and a seed. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- A process with `N` independent Gaussian increments of covariances `b`, and a mark
of law `ρ` and an independent uniform seed known at the start. -/
structure Walk (N : ℕ) (b : ℕ → Mt r) (ρ : Measure Θ) {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) where
  G : ℕ → MeasurableSpace Ω
  mono : Monotone G
  le : ∀ k, G k ≤ mΩ
  g : ℕ → Ω → Ev r
  g_meas : ∀ k < N, Measurable[G (k + 1)] (g k)
  g_law : ∀ k < N, μ.map (g k) = gau (b k)
  g_indep : ∀ k < N, Indep (MeasurableSpace.comap (g k) inferInstance) (G k) μ
  mark : Ω → Θ
  seed : Ω → unitInterval
  mark_meas : Measurable[G 0] mark
  mark_law : μ.map mark = ρ
  seed_meas : Measurable[G 0] seed
  seed_law : μ.map seed = volume
  seed_indep : IndepFun mark seed μ

variable {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The vector built from controls. -/
def mix (q : ℕ → Mt r) (N : ℕ) (w : ℕ → Ω → Ev r) (ω : Ω) : Ev r := ∑ i ∈ Finset.range (N + 1), act (q i) (w i ω)

/-- The prices with inverses the sums of the later squares. -/
def prices (q : ℕ → Mt r) (N k : ℕ) : Mt r := (tail (fun i => q i * q i) N k)⁻¹

/-- A vector built from predictable controls costs at most the controls. -/
theorem mix_frame {G : ℕ → MeasurableSpace Ω} (hG : Monotone G) (hle : ∀ k, G k ≤ mΩ) {N : ℕ} {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hT : ∀ k ≤ N, IsUnit (tail (fun i => q i * q i) N k)) {w : ℕ → Ω → Ev r} (hw : ∀ k ≤ N, Measurable[G k] (w k))
    (hL : ∀ k ≤ N, MemLp (w k) 2 μ) :
    Measurable[G N] (mix q N w) ∧ MemLp (mix q N w) 2 μ ∧
      frame μ (prices q N) G N (mix q N w) ≤ ∑ i ∈ Finset.range (N + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ := by
  have hle' {i : ℕ} (hi : i ∈ Finset.range (N + 1)) : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hX : MemLp (mix q N w) 2 μ :=
    memLp_finsetSum (Finset.range (N + 1)) (f := fun i ω => act (q i) (w i ω)) fun i hi => MemLp.act' (hL i (hle' hi)) _
  refine ⟨?_, hX, ?_⟩
  · refine sum_meas _ (fun i ω => act (q i) (w i ω)) fun i hi => ?_
    exact (act (q i)).continuous.measurable.comp ((hw i (hle' hi)).mono (hG (hle' hi)) le_rfl)
  · let w' (i : ℕ) : Ω → Ev r := if i ≤ N then w i else 0
    have hw' {i : ℕ} (hi : i ≤ N) : w' i = w i := if_pos hi
    have h1 := lower (μ := μ) hG hle hX hq (N := N) hT
      (w := w') (fun i => by
        by_cases hi : i ≤ N
        · rw [hw' hi]; exact hL i hi
        · rw [show w' i = 0 from if_neg hi]; exact MemLp.zero)
      (fun i => by
        by_cases hi : i ≤ N
        · rw [hw' hi]; exact (hw i hi).stronglyMeasurable.aestronglyMeasurable
        · rw [show w' i = 0 from if_neg hi]; exact aestronglyMeasurable_zero)
      (Eventually.of_forall fun ω => Finset.sum_congr rfl fun i hi => by rw [hw' (hle' hi)])
    have h2 : ∑ i ∈ Finset.range (N + 1), ∫ ω, ‖w' i ω‖ ^ 2 ∂μ = ∑ i ∈ Finset.range (N + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ :=
      Finset.sum_congr rfl fun i hi => by rw [hw' (hle' hi)]
    rw [h2] at h1
    exact h1

variable {S : Sched r}

/-- A system at the dates of a grid. -/
def System.walk (Y : System S ρ μ) {n : ℕ} (hn : 0 < n) : Walk (S.m * n) (S.fb n) ρ μ where
  G := Y.at n
  mono := Y.at_mono n
  le := Y.at_le n
  g := Y.dB n
  g_meas _ hk := Y.dB_meas hn hk
  g_law _ hk := Y.dB_law hn hk
  g_indep _ hk := Y.dB_indep hn hk
  mark := Y.mark
  seed := Y.seed
  mark_meas := by
    have := Y.mark_meas
    have e : ((0:ℕ):ℝ) / n = 0 := by simp
    show Measurable[Y.F (((0:ℕ):ℝ) / n)] Y.mark
    rwa [e]
  mark_law := Y.mark_law
  seed_meas := by
    have := Y.seed_meas
    have e : ((0:ℕ):ℝ) / n = 0 := by simp
    show Measurable[Y.F (((0:ℕ):ℝ) / n)] Y.seed
    rwa [e]
  seed_law := Y.seed_law
  seed_indep := Y.seed_indep

theorem Sched.root_tail (S : Sched r) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {k : ℕ}
    (hk : k ≤ S.m * n) : tail (fun i => q i * q i) (S.m * n) k = S.inv ((k:ℝ) / n) := by
  rw [← S.tail_wt hn hk]
  refine Finset.sum_congr rfl fun i hi => hqq i ?_
  have := (Finset.mem_Ico.mp hi).2; omega

theorem System.frame_grid (Y : System S ρ μ) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) (X : Ω → Ev r) :
    frame μ (prices q (S.m * n)) (Y.at n) (S.m * n) X = Y.grid X n :=
  frame_congr (fun k hk => by rw [prices, S.root_tail hn hqq hk]; rfl) _
end Projection.Law
#print axioms Projection.Law.mix_frame
