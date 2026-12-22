import Pursuit.LevMeas
/-! **The lower bound.** If the pressure stayed below the infimum of the formula along a sequence of
dimensions, then for every tree there would be dimensions, as large as we like, with a small mean
increment and small defects. Along these the increments have a larger limit. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Clock Projection.Clock.Bulk Projection.Pressure

/-- A sequence with increments bounded from below. -/
theorem climb_sum {S : ℕ → ℝ} {c : ℝ} {N₀ : ℕ} (h : ∀ N ≥ N₀, c ≤ S (N + 1) - S N) (j : ℕ) : S N₀ + j * c ≤ S (N₀ + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := h (N₀ + j) (Nat.le_add_right _ _)
    rw [← add_assoc]; push_cast; linarith

/-- **Almost all amplitudes are good at a fixed angle.** -/
theorem Plan.good_at {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : Plan r X Y) [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
    {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) (θ : ℝ) (fit : ∀ n, (T.series n).Fit (Measure.dirac θ) n (pick n)) :
    ∀ᵐ x : ℕ → ℝ ∂amps, ∃ hx : ∀ i, x i ∈ Ioc (1:ℝ) 2, ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ),
      Tendsto (fun j => defect ((T.march hp θ hx).law j : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0) := by
  have all := Measure.ae_ae_of_ae_prod (fits (Measure.dirac θ) T.series fit)
  rw [ae_dirac_eq, eventually_pure] at all
  filter_upwards [all] with x hx
  have h1 : ∀ i, x i ∈ Ioc (1:ℝ) 2 := hx.1
  refine ⟨h1, ?_⟩
  exact hx.2

namespace Floor
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] (F : Floor (Fin r) Y)
variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- Small mean increments. -/
theorem small_gain (n : ℕ) {I ε : ℝ} (hε : 0 < ε) (low : ∃ᶠ N in atTop, quench F.h F.ν (F.σ N) (F.E N) / (F.D₀ + N : ℕ) < I - ε) : ∃ᶠ N in atTop, ∫ x, F.gain n N x ∂amps < I - ε / 2 := by
  by_contra no
  rw [Filter.not_frequently] at no
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp no
  have st (N : ℕ) (h : N ≥ N₀) : I - ε / 2 ≤ score F n (N + 1) - score F n N := by
    rw [← (F.score_gain n N).2]; exact not_lt.mp (hN N h)
  set κ : ℝ := F.h.b + 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card (Fin r) * (Fintype.card (Fin r) * 2))))) with hκ
  set c : ℝ := score F n N₀ - κ - (F.D₀ + N₀ : ℕ) * (I - ε / 2) with hc
  have dims : Tendsto (fun N => ((F.D₀ + N : ℕ) : ℝ)) atTop atTop := F.sizes.d_grow
  have g : Tendsto (fun N => 16 * (F.sizes.g N / (F.D₀ + N : ℕ)) - c / (F.D₀ + N : ℕ)) atTop (𝓝 0) := by
    have a : Tendsto (fun N => F.sizes.g N / (F.D₀ + N : ℕ)) atTop (𝓝 0) := F.sizes.g_small
    have := (a.const_mul 16).sub (tendsto_const_nhds.div_atTop dims (a := c))
    rwa [mul_zero, sub_zero] at this
  obtain ⟨N, h1, h2, h3⟩ := (low.and_eventually ((eventually_ge_atTop N₀).and (g.eventually (gt_mem_nhds (half_pos hε))))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  have d0 := F.dim_pos (N₀ + j)
  have a := climb_sum st j
  have b := F.score_near n (N₀ + j)
  rw [← hκ] at b
  rw [div_lt_iff₀ d0] at h1
  have e : 16 * (F.sizes.g (N₀ + j) / (F.D₀ + (N₀ + j) : ℕ)) - c / (F.D₀ + (N₀ + j) : ℕ) = (16 * F.sizes.g (N₀ + j) - c) / (F.D₀ + (N₀ + j) : ℕ) := by ring
  rw [e, div_lt_iff₀ d0] at h3
  have f : ((F.D₀ + (N₀ + j) : ℕ) : ℝ) = (F.D₀ + N₀ : ℕ) + j := by push_cast; ring
  rw [f] at h1 h3
  rw [hc] at h3
  linarith

/-- **The lower bound.** -/
theorem quench_low [Nonempty (Fin r)] (t : Sharp F.h) (inv : ∀ N, Rotation.Invariant ((F.σ N).map fr)) {I : ℝ} (hI : ∀ p : Law.Path r, I ≤ F.h.price F.ν F.α p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, I - ε ≤ quench F.h F.ν (F.σ N) (F.E N) / (F.D₀ + N : ℕ) := by
  let _ : MeasurableSpace (Mat (Fin r)) := borel _
  have _ : BorelSpace (Mat (Fin r)) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat (Fin r)) := inferInstance
  by_contra bad
  rw [Filter.not_eventually] at bad
  have bad' : ∃ᶠ N in atTop, quench F.h F.ν (F.σ N) (F.E N) / (F.D₀ + N : ℕ) < I - ε := bad.mono fun N h => not_le.mp h
  obtain ⟨κ, hκ⟩ := F.gain_floor inv t
  choose pick hpick using fun n => ((F.small_gain n hε bad').and_eventually ((eventually_ge_atTop n).and (((F.plan.series n).fit (Measure.dirac (Real.pi / 2)) n).and hκ))).exists
  have hp : Tendsto pick atTop atTop := tendsto_atTop_mono (fun n => (hpick n).2.1) tendsto_id
  have all := F.plan.good_at hp (Real.pi / 2) fun n => (hpick n).2.2.1
  let f : ℕ → (ℕ → ℝ) → ℝ := fun n x => min (F.gain n (pick n) x) (I - ε / 8)
  have mf (n) : Measurable (f n) := (F.gain_meas n (pick n)).min measurable_const
  have bd (n) : ∀ᵐ x ∂amps, ‖f n x‖ ≤ |κ| + |I - ε / 8| := by
    filter_upwards [amps_range] with x hx
    have a := (hpick n).2.2.2 n x hx
    have b := neg_abs_le (I - ε / 8)
    have c := le_abs_self (I - ε / 8)
    have d := le_abs_self κ
    have e := abs_nonneg κ
    have e' := abs_nonneg (I - ε / 8)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  have lim : ∀ᵐ x ∂amps, Tendsto (fun n => f n x) atTop (𝓝 ((fun _ => I - ε / 8) x)) := by
    filter_upwards [all] with x hx
    obtain ⟨h1, H⟩ := hx
    have a := gain_low (F := F) hp h1 H t inv hI (show 0 < ε / 8 by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [a] with n h
    change I - ε / 8 = min (F.gain n (pick n) x) (I - ε / 8)
    rw [min_eq_right h]
  have T := tendsto_integral_of_dominated_convergence (μ := amps) (fun _ => |κ| + |I - ε / 8|) (fun n => (mf n).aestronglyMeasurable) (integrable_const _) bd lim
  rw [integral_const, probReal_univ, one_smul] at T
  have up (n) : ∫ x, f n x ∂amps ≤ I - ε / 2 :=
    (integral_mono (Integrable.of_bound (mf n).aestronglyMeasurable _ (bd n)) (F.score_gain n (pick n)).1 fun x => min_le_left _ _).trans (hpick n).1.le
  have := le_of_tendsto' T up
  linarith
end Floor

variable {r : ℕ} {Y : Type} [MeasurableSpace Y]
variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- **The lower bound of the pressure.** -/
theorem pressure_lower [Nonempty (Fin r)] (h : Pot Y (Fin r)) (t : Sharp h) (ν : Measure Y) [IsProbabilityMeasure ν] {D₀ : ℕ} (D0 : 0 < D₀) (σ : ∀ N, Measure (St (D₀ + N) (Fin r))) [∀ N, IsProbabilityMeasure (σ N)]
    (inv : ∀ N, Rotation.Invariant ((σ N).map fr)) {α : ℝ} (α0 : 0 ≤ α) {I : ℝ} (hI : ∀ p : Law.Path r, I ≤ h.price ν α p) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℕ, ∀ᶠ N in atTop, I - ε ≤ quench h ν (σ N) (front (Nat.le_add_right ⌊α * ((D₀ + N : ℕ) : ℝ)⌋₊ s)) / (D₀ + N : ℕ) := by
  obtain ⟨k, s, h0, h1, hm, near, -, -⟩ := exists_grids (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  choose P hB hA using fun n => exists_rig (r := Fin r) (h0 n) (hm n) (β := fun _ => 1) (a := fun _ => 0) (fun _ => zero_le_one) monotone_const (fun _ => le_rfl) (fun _ => le_rfl) monotone_const
  let F : Floor (Fin r) Y := { h := h, ν := ν, D₀ := D₀, D0 := D0, σ := σ, α := α, α0 := α0, k := fun n => k n + 1, s := s, h0 := h0, h1 := h1, hm := hm, near := near, P := P, hB := hB, hA := hA }
  exact ⟨F.spare, F.quench_low t inv hI hε⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.Floor.quench_low
#print axioms Projection.Gibbs.pressure_lower
