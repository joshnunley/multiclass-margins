import Pursuit.RowSure
import Pursuit.Costform
/-! **The marked pressure formula, Theorem 1.** The rows are standard normal, their marks are
independent with any law, the number of rows is proportional to the dimension, and the frame has the
rotation invariant law. For every bounded potential that is Lipschitz in the scores, the log
normalizer divided by the dimension converges to the infimum of `A(q) + α Φ(q)` over step paths, in
mean and almost surely. No input is assumed. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {r : ℕ} [Nonempty (Fin r)] {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ} {n d : ℕ → ℕ} {α : ℝ}
  [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- **Theorem 1, convergence in mean.** -/
theorem pressure_mean (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (hd : Tendsto d atTop atTop) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k)) :
    Tendsto (fun k => (∫ z, logpart (σ k) F z.1 z.2 ∂(Measure.pi fun _ : Fin (n k) => ν).prod (Law.gaussMatrix (n k) (d k))) / d k) atTop (𝓝 (infimum F ν α)) := by
  choose ρ pρ eρ using fun k => exists_state (hσ k)
  have inv (k : ℕ) : Rotation.Invariant ((ρ k).map fr) := by rw [eρ k]; exact hσ k
  refine (lip_limit (ν := ν) mF hF hd hn ρ inv).congr fun k => ?_
  rw [← eρ k, logpart_mean mF]

/-- **Theorem 1, almost sure convergence.** The systems for different `k` may depend on each other in
any way. The dimension grows at least linearly in `k`. -/
theorem pressure_sure (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) {c : ℝ} (hc : 0 < c) (grow : ∀ᶠ k : ℕ in atTop, c * k ≤ d k) (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α))
    (hσ : ∀ k, Rotation.Invariant (σ k)) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Y} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ν).prod (Law.gaussMatrix (n k) (d k))) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => logpart (σ k) F (θ k ω) (X k ω) / d k) atTop (𝓝 (infimum F ν α)) := by
  classical
  choose ρ pρ eρ using fun k => exists_state (hσ k)
  have inv (k : ℕ) : Rotation.Invariant ((ρ k).map fr) := by rw [eρ k]; exact hσ k
  have hd : Tendsto d atTop atTop := by
    have a : Tendsto (fun k : ℕ => c * (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hc
    exact tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' atTop grow a)
  have lim := lip_limit (ν := ν) mF hF hd hn ρ inv
  have α0 : 0 ≤ α := ge_of_tendsto' hn fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB (y : Y) (x : Fin r → ℝ) : |F y x| ≤ B := (hF y).bdd (toLp 2 x)
  let e (k : ℕ) : ℝ := meanlog F ν (ρ k) (Finset.univ : Finset (Fin (n k)))
  set V : ℝ := (α + 1) * ((2 * B) ^ 2 + 1) with hV
  have V0 : 0 < V := by positivity
  have key (ε : ℝ) (ε0 : 0 < ε) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, |logpart (σ k) F (θ k ω) (X k ω) - e k| < ε * d k := by
    let good (k : ℕ) : Prop := c * k ≤ d k ∧ 0 < d k ∧ (n k : ℝ) / d k < α + 1
    have hg : ∀ᶠ k in atTop, good k := grow.and ((hd.eventually_gt_atTop 0).and (hn.eventually (gt_mem_nhds (by linarith))))
    let s (k : ℕ) : Set Ω := if good k then {ω | ε * d k ≤ |logpart (σ k) F (θ k ω) (X k ω) - e k|} else ∅
    set κ : ℝ := ε ^ 2 * c / (2 * V) with hκ
    have κ0 : 0 < κ := by positivity
    have hs (k : ℕ) : μ (s k) ≤ ENNReal.ofReal (2 * Real.exp (-κ) ^ k) := by
      by_cases g : good k
      · obtain ⟨g1, g2, g3⟩ := g
        have dk : (0:ℝ) < d k := Nat.cast_pos.mpr g2
        rw [div_lt_iff₀ dk] at g3
        have mL : Measurable fun z : (Fin (n k) → Y) × (Fin (n k) → Fin (d k) → ℝ) => logpart (σ k) F z.1 z.2 := by
          have := logpart_meas (ρ := ρ k) (n := n k) mF
          rwa [eρ k] at this
        let v : ℝ≥0 := ⟨V * d k, by positivity⟩
        have hv : (n k : ℝ) * (2 * B) ^ 2 ≤ v := by
          change (n k : ℝ) * (2 * B) ^ 2 ≤ V * d k
          have a := mul_le_mul g3.le (show (2 * B) ^ 2 ≤ (2 * B) ^ 2 + 1 by linarith) (sq_nonneg _) (by positivity)
          rw [hV]; linarith
        have t := logpart_tails (ν := ν) (ρ := ρ k) (n := n k) mF hB (δ := ε * d k) (by positivity) hv
        rw [eρ k, ← hlaw k, Measure.map_apply_of_aemeasurable (hm k) (measurableSet_le measurable_const (mL.sub_const _).abs)] at t
        rw [show s k = {ω | ε * d k ≤ |logpart (σ k) F (θ k ω) (X k ω) - e k|} from if_pos ⟨g1, g2, by rw [div_lt_iff₀ dk]; exact g3⟩]
        refine t.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ zero_le_two))
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.mpr ?_
        change -(ε * d k) ^ 2 / (2 * (V * d k)) ≤ k * -κ
        have a : -(ε * d k) ^ 2 / (2 * (V * d k)) = -(ε ^ 2 / (2 * V) * d k) := by field_simp
        have b : ε ^ 2 / (2 * V) * (c * k) ≤ ε ^ 2 / (2 * V) * d k := mul_le_mul_of_nonneg_left g1 (by positivity)
        have b' : ε ^ 2 / (2 * V) * (c * k) = k * κ := by rw [hκ]; ring
        rw [a]; linarith
      · rw [show s k = ∅ from if_neg g, measure_empty]; exact zero_le
    have sum : Summable fun k : ℕ => 2 * Real.exp (-κ) ^ k := (summable_geometric_of_lt_one (Real.exp_pos _).le ((Real.exp_lt_exp.mpr (show -κ < 0 by linarith)).trans_eq Real.exp_zero)).mul_left 2
    have fin : ∑' k, μ (s k) ≠ ∞ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hs)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) sum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem fin] with ω hω
    filter_upwards [hω, hg] with k h1 h2
    rw [show s k = {ω | ε * d k ≤ |logpart (σ k) F (θ k ω) (X k ω) - e k|} from if_pos h2] at h1
    exact not_le.mp h1
  have all : ∀ᵐ ω ∂μ, ∀ m : ℕ, ∀ᶠ k in atTop, |logpart (σ k) F (θ k ω) (X k ω) - e k| < 1 / ((m:ℝ) + 1) * d k := ae_all_iff.mpr fun m => key _ (by positivity)
  filter_upwards [all] with ω hω
  have z : Tendsto (fun k => logpart (σ k) F (θ k ω) (X k ω) / d k - e k / d k) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε ε0
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
    filter_upwards [hω m, hd.eventually_gt_atTop 0] with k h1 h2
    have dk : (0:ℝ) < d k := Nat.cast_pos.mpr h2
    rw [Real.dist_eq, sub_zero, ← sub_div, abs_div, abs_of_pos dk, div_lt_iff₀ dk]
    exact h1.trans_le (mul_le_mul_of_nonneg_right hm.le dk.le)
  have := z.add lim
  rw [zero_add] at this
  exact this.congr fun k => by ring
end Projection.Gibbs

namespace Projection.Law
open Projection.Gibbs
variable {r : ℕ} [Nonempty (Fin r)] {Θ : Type} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ] {n d : ℕ → ℕ}
  [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]
  {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k))
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hm : ∀ k, AEMeasurable (fun ω => (θ k ω, X k ω)) μ) (hlaw : ∀ k, μ.map (fun ω => (θ k ω, X k ω)) = (Measure.pi fun _ : Fin (n k) => ρ).prod (gaussMatrix (n k) (d k)))
include hc hn hα hd hσ hm hlaw

/-- **The marked pressure formula** in the form that Theorem 7 uses. -/
theorem formula_sure {L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) :
    ∀ᵐ ω ∂μ, Tendsto (logZ σ H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (formula α ρ H)) := by
  let F : Θ → (Fin r → ℝ) → ℝ := fun y x => H (toLp 2 (y, toLp 2 x))
  have mF : Measurable (Function.uncurry F) := by
    have m : Measurable fun q : Θ × (Fin r → ℝ) => (toLp 2 (q.1, (toLp 2 q.2 : Ev r)) : Joint Θ r) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_fst.prodMk ((WithLp.measurable_toLp 2 _).comp measurable_snd))
    exact hH.lipschitz.continuous.measurable.comp m
  have hF (y : Θ) : Tame L B (onScores F y) := hH.section y
  have grow : ∀ᶠ k : ℕ in atTop, c / (α + 1) * k ≤ d k := by
    filter_upwards [hn, hd.eventually (gt_mem_nhds (show α < α + 1 by linarith)), hd.eventually (lt_mem_nhds hα)] with k h1 h2 h3
    have dk : (0:ℝ) < d k := by
      rcases Nat.eq_zero_or_pos (d k) with h | h
      · rw [h, Nat.cast_zero, div_zero] at h3; exact absurd h3 (lt_irrefl _)
      · exact Nat.cast_pos.mpr h
    rw [div_lt_iff₀ dk] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  exact pressure_sure (ν := ρ) mF hF (div_pos hc (by linarith)) grow hd hσ hm hlaw

/-- The rows alone. -/
theorem rows_only (k : ℕ) : AEMeasurable (X k) μ ∧ μ.map (X k) = gaussMatrix (n k) (d k) := by
  have a := measurable_snd.comp_aemeasurable (hm k)
  refine ⟨a, ?_⟩
  have b := AEMeasurable.map_map_of_aemeasurable (measurable_snd (α := Fin (n k) → Θ) (β := Fin (n k) → Fin (d k) → ℝ)).aemeasurable (hm k)
  rw [hlaw k, Measure.map_snd_prod, measure_univ, one_smul] at b
  exact b.symm

variable [IsProbabilityMeasure μ] {u : ℝ} (hu : u ^ 2 = α⁻¹)
include hu

/-- **Equation (22).** The largest average of a bounded Lipschitz test over frames converges almost
surely to the least reward over schedules and prices. -/
theorem maximum_sure [∀ k, NeZero (n k)] (Z : Systems r ρ) {L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) :
    ∀ᵐ ω ∂μ, Tendsto (top H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (⨅ S : Sched r, Z.reward u H S)) :=
  maximum_formula hc hn hα hd hu hσ (fun k => (rows_only hc hn hα hd hσ hm hlaw k).1) (fun k => (rows_only hc hn hα hd hσ hm hlaw k).2)
    (fun _ _ _ h => formula_sure hc hn hα hd hσ hm hlaw h) Z hH

/-- **Theorem 7.** Almost surely the possible weak limits of the empirical laws of marks and scores
are exactly the laws that satisfy the price inequality for every schedule and compatible price, and
each of them is approached along the full sequence. -/
theorem possible_laws_sure [∀ k, NeZero (n k)] (Z : Systems r ρ) : ∀ᵐ ω ∂μ, ∀ ν : ProbabilityMeasure (Joint Θ r), List.TFAE [
      ∀ S : Sched r, (Z.sys S).least u ν ≤ ENNReal.ofReal S.budget,
      ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
        Tendsto (fun k => empP (sample (θ k ω) (U k) (X k ω))) atTop (𝓝 ν),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (U j)ᵀ * U j = 1) ∧
        Tendsto (fun j => empP (sample (θ (φ j) ω) (U j) (X (φ j) ω))) atTop (𝓝 ν)] :=
  possible_laws_cost hc hn hα hd hu hσ (fun k => (rows_only hc hn hα hd hσ hm hlaw k).1) (fun k => (rows_only hc hn hα hd hσ hm hlaw k).2)
    (fun _ _ _ h => formula_sure hc hn hα hd hσ hm hlaw h) Z
end Projection.Law
#print axioms Projection.Gibbs.pressure_mean
#print axioms Projection.Gibbs.pressure_sure
#print axioms Projection.Law.formula_sure
#print axioms Projection.Law.maximum_sure
#print axioms Projection.Law.possible_laws_sure
