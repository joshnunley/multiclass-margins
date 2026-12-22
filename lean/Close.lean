import Feas
import Coupling
import Pursuit.Wass
/-! A sample that is close to a law on the cones in quadratic transport distance is close to its
projection on the cones, and the projected rows carry little energy on small sets. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law Transport
variable {r : ℕ} (Δ : Simplex r)

theorem push_pair_sq (t : ℝ) (i l : Fin (r + 1)) {y z : Ev r} (hz : z ∈ Δ.cone l t) {M e : ℝ} (h1 : ‖y - z‖ ≤ e) (h2 : ‖tag i - tag l‖ ≤ e) :
    ‖Δ.push t i y‖ ^ 2 ≤ (3 + 3 * t ^ 2 + 3 * M ^ 2) * e ^ 2 + 3 * Transport.excess M ‖z‖ := by
  have he : 0 ≤ e := (norm_nonneg _).trans h1
  have hex := (Entry.pieces (M := M) (norm_nonneg z)).1
  by_cases h : i = l
  · subst h
    have h3 := Δ.push_least hz y
    have h4 : ‖z - y‖ ^ 2 ≤ e ^ 2 := by rw [norm_sub_rev]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h5 : 0 ≤ (2 + 3 * t ^ 2 + 3 * M ^ 2) * e ^ 2 := by positivity
    nlinarith [sq_nonneg ‖z - Δ.near t i y‖]
  · have h3 : 1 ≤ e := (tag_far h).trans h2
    have h4 := push_size Δ t i y
    have h5 : ‖y‖ ≤ e + ‖z‖ := by have := norm_sub_norm_le y z; linarith
    have h6 : ‖Δ.push t i y‖ ^ 2 ≤ (e + ‖z‖ + |t|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have h7 := (Entry.pieces (M := M) (norm_nonneg z)).2
    have h8 : 1 ≤ e ^ 2 := one_le_pow₀ h3
    have h9 : (e + ‖z‖ + |t|) ^ 2 ≤ 3 * (e ^ 2 + ‖z‖ ^ 2 + t ^ 2) := by
      rw [← sq_abs t]; nlinarith [sq_nonneg (e - ‖z‖), sq_nonneg (e - |t|), sq_nonneg (‖z‖ - |t|)]
    have h10 : t ^ 2 ≤ t ^ 2 * e ^ 2 := le_mul_of_one_le_right (sq_nonneg _) h8
    have h11 : M ^ 2 ≤ M ^ 2 * e ^ 2 := le_mul_of_one_le_right (sq_nonneg _) h8
    linarith

theorem near_excess (t : ℝ) (i : Fin (r + 1)) (y z : Ev r) {R e : ℝ} (h1 : ‖y - z‖ ≤ e) :
    Transport.excess R ‖Δ.near t i y‖ ≤ 8 * ‖Δ.push t i y‖ ^ 2 + 8 * e ^ 2 + 2 * Transport.excess (R / 2) ‖z‖ := by
  have he : 0 ≤ e := (norm_nonneg _).trans h1
  have hp := norm_nonneg (Δ.push t i y)
  have hz := norm_nonneg z
  have hex := (Entry.pieces (M := R / 2) hz).1
  have h2 : ‖Δ.near t i y‖ ≤ ‖Δ.push t i y‖ + e + ‖z‖ := by
    have h3 : ‖Δ.near t i y‖ ≤ ‖y‖ + ‖Δ.push t i y‖ := norm_add_le _ _
    have := norm_sub_norm_le y z
    linarith
  have hw : (‖Δ.push t i y‖ + e) ^ 2 ≤ 2 * ‖Δ.push t i y‖ ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (‖Δ.push t i y‖ - e)]
  unfold Transport.excess at hex ⊢
  split_ifs with h3 h4 h4
  · have h5 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (‖Δ.push t i y‖ + e - ‖z‖)]
  · have h5 : ‖Δ.near t i y‖ ≤ 2 * (‖Δ.push t i y‖ + e) := by linarith [not_lt.mp h4]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith
  · positivity
  · positivity

variable {ν : Measure (Joint (Ev (r + 1)) r)} [IsProbabilityMeasure ν]

/-- The energy of the scores beyond a level. -/
def outer (ν : Measure (Joint (Ev (r + 1)) r)) (M : ℝ) : ℝ := ∫ x, Transport.excess M ‖x.snd‖ ∂ν

theorem cut_le (M x : ℝ) : 0 ≤ Transport.excess M x ∧ Transport.excess M x ≤ x ^ 2 := by
  unfold Transport.excess; split_ifs <;> constructor <;> first | positivity | exact le_rfl

theorem cut_meas (M : ℝ) : Measurable (Transport.excess M) := Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

theorem snd_cont : Continuous fun x : Joint (Ev (r + 1)) r => x.snd := (WithLp.prod_continuous_ofLp 2 _ _).snd

theorem snd_int (h2 : ∫⁻ x, edist x 0 ^ 2 ∂ν ≠ ⊤) : Integrable (fun x : Joint (Ev (r + 1)) r => ‖x.snd‖ ^ 2) ν := by
  refine ⟨(snd_cont.norm.pow 2).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (lt_top_iff_ne_top.mpr h2)
  rw [edist_dist, dist_zero_right, ← ENNReal.ofReal_pow (norm_nonneg _), Real.enorm_eq_ofReal (sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := WithLp.prod_norm_sq_eq_of_L2 x
  rw [this]; exact le_add_of_nonneg_left (sq_nonneg _)

theorem outer_int (h2 : ∫⁻ x, edist x 0 ^ 2 ∂ν ≠ ⊤) (M : ℝ) : Integrable (fun x : Joint (Ev (r + 1)) r => Transport.excess M ‖x.snd‖) ν :=
  (snd_int h2).mono' ((cut_meas M).comp snd_cont.norm.measurable).aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cut_le _ _).1]; exact (cut_le _ _).2)

/-- The energy beyond a high level is small. -/
theorem outer_small (h2 : ∫⁻ x, edist x 0 ^ 2 ∂ν ≠ ⊤) {ε : ℝ} (hε : 0 < ε) : ∃ M : ℝ, 0 ≤ M ∧ outer ν M ≤ ε := by
  have h : Tendsto (fun k : ℕ => outer ν k) atTop (𝓝 (∫ _ : Joint (Ev (r + 1)) r, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x.snd‖ ^ 2) (fun k => (outer_int h2 k).1) (snd_int h2) (fun k => Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (cut_le _ _).1]; exact (cut_le _ _).2) (Eventually.of_forall fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x.snd‖⌉₊] with k hk
    rw [Transport.excess, if_neg (not_lt.mpr ((Nat.le_ceil _).trans (by exact_mod_cast hk)))]
  rw [integral_zero] at h
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds hε)).exists
  exact ⟨k, Nat.cast_nonneg _, hk.le⟩
end Multi
#print axioms Multi.outer_small
#print axioms Multi.near_excess
