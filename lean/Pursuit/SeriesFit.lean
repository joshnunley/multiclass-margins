import Pursuit.Track
/-! **A sequence of systems on finer and finer trees.** For each tree the errors of finitely many
perturbations are small in mean at large sizes. So sizes can be chosen such that, for almost every
choice of the parameter and the amplitudes, all errors tend to zero along the sequence of trees. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

variable {r : Type} [Fintype r] [DecidableEq r]

/-- A list of all products of kernels. -/
def every (r : Type) [Fintype r] : ℕ → List (Name r) := (exists_surjective_nat (List (Name r))).choose

omit [DecidableEq r] in
theorem every_all (l : List (Name r)) : ∃ e, every r e = l := (exists_surjective_nat (List (Name r))).choose_spec l

namespace Series
variable {k : ℕ} {s : Fin k → ℝ} {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

/-- The place of a product of kernels in the perturbation. -/
def spot (s : Fin k → ℝ) (l : List (Name r)) : ℕ := if h : 0 < peak s l then (names_all (⟨l, h⟩ : Good r s)).choose else 0

theorem spot_eq {l : List (Name r)} (h : 0 < peak s l) : (names r s (spot s l)).1 = l := by
  rw [spot, dif_pos h, (names_all (⟨l, h⟩ : Good r s)).choose_spec]

/-- The bound for the error of a product of kernels. -/
def gap (l : List (Name r)) (N : ℕ) (w : Θ × (ℕ → ℝ)) : ℝ≥0∞ :=
  ENNReal.ofReal (peak s (names r s (spot s l)).1 * (heft r s (spot s l))⁻¹) * S.err (spot s l) N w

theorem gap_meas [Nonempty Θ] (l : List (Name r)) (N : ℕ) : Measurable (S.gap l N) := (S.err_meas _ _).const_mul _

theorem gap_tendsto [Nonempty Θ] (τ : Measure Θ) [IsProbabilityMeasure τ] (l : List (Name r)) : Tendsto (fun N => ∫⁻ w, S.gap l N w ∂τ.prod amps) atTop (𝓝 0) := by
  have t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (peak s (names r s (spot s l)).1 * (heft r s (spot s l))⁻¹)) (S.err_tendsto τ (spot s l)) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at t
  refine t.congr fun N => ?_
  exact (lintegral_const_mul _ (S.err_meas _ _)).symm

/-- The size `N` is large enough for the first `m` products of kernels. -/
def Fit (τ : Measure Θ) (m N : ℕ) : Prop := ∀ j ≤ m, spot s (every r j) < N + 1 ∧ ∫⁻ w, S.gap (every r j) N w ∂τ.prod amps ≤ (2⁻¹ : ℝ≥0∞) ^ m

theorem fit [Nonempty Θ] (τ : Measure Θ) [IsProbabilityMeasure τ] (m : ℕ) : ∀ᶠ N in atTop, S.Fit τ m N := by
  have a (j : ℕ) : ∀ᶠ N in atTop, spot s (every r j) < N + 1 ∧ ∫⁻ w, S.gap (every r j) N w ∂τ.prod amps ≤ (2⁻¹ : ℝ≥0∞) ^ m := by
    refine ((eventually_ge_atTop (spot s (every r j))).mono fun N h => Nat.lt_succ_of_le h).and ?_
    exact (ENNReal.tendsto_nhds_zero.mp (S.gap_tendsto τ (every r j))) _ (ENNReal.pow_pos (by simp) m)
  have b := (Finset.range (m + 1)).eventually_all.mpr fun j _ => a j
  exact b.mono fun N h j hj => h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

theorem gap_le {l : List (Name r)} {N : ℕ} (h : spot s l < N + 1) {w : Θ × (ℕ → ℝ)} (hw : ∀ i, w.2 i ∈ Ioc (1:ℝ) 2) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ) :
    ENNReal.ofReal |defect (S.law N w : Measure (Sheet (Block r))) (mono l) i f| ≤ ENNReal.ofReal ‖f‖ * S.gap l N w := by
  by_cases hl : 0 < peak s l
  · have e : mono l = mono (names r s (spot s l)).1 := by rw [spot_eq hl]
    rw [e, gap, ← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact S.defect_err h hw i f
  · have z : defect (S.law N w : Measure (Sheet (Block r))) (mono l) i f = 0 := (S.sys _ w.1).dull (S.tr _) (S.ρ _) (S.ν _) S.h0 S.hm (S.F_meas _) (S.unit _) _ hl i f
    rw [z, abs_zero, ENNReal.ofReal_zero]
    exact bot_le
end Series

/-- **Almost all errors tend to zero.** -/
theorem fits {Θ : Type} [MeasurableSpace Θ] [Nonempty Θ] (τ : Measure Θ) [IsProbabilityMeasure τ] {k : ℕ → ℕ} {s : ∀ n, Fin (k n) → ℝ} (S : ∀ n, Series r (s n) Θ) {N : ℕ → ℕ}
    (hN : ∀ n, (S n).Fit τ n (N n)) [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] :
    ∀ᵐ w ∂τ.prod amps, (∀ i, w.2 i ∈ Ioc (1:ℝ) 2) ∧ ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ),
      Tendsto (fun j => defect ((S j).law (N j) w : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0) := by
  have a : ∀ᵐ w ∂τ.prod amps, ∀ e, Tendsto (fun j => (S j).gap (every r e) (N j) w) atTop (𝓝 0) := by
    refine ae_all_iff.mpr fun e => ?_
    -- the sum of the errors is finite
    have fin : ∑' j, ∫⁻ w, (S (j + e)).gap (every r e) (N (j + e)) w ∂τ.prod amps ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j) ?_ (ENNReal.tsum_le_tsum fun j => ?_)
      · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]; exact ENNReal.ofNat_ne_top
      · refine ((hN (j + e) e (Nat.le_add_left _ _)).2).trans ?_
        exact pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.mpr (by norm_num)) (Nat.le_add_right _ _)
    rw [← lintegral_tsum fun j => ((S (j + e)).gap_meas _ _).aemeasurable] at fin
    have m : Measurable fun w => ∑' j, (S (j + e)).gap (every r e) (N (j + e)) w := Measurable.tsum fun j => (S (j + e)).gap_meas _ _
    filter_upwards [ae_lt_top m fin] with w hw
    exact (tendsto_add_atTop_iff_nat (f := fun j => (S j).gap (every r e) (N j) w) e).mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne)
  have b : ∀ᵐ w ∂τ.prod amps, ∀ i, w.2 i ∈ Ioc (1:ℝ) 2 := (measurePreserving_snd (μ := τ) (ν := amps)).quasiMeasurePreserving.ae amps_range
  filter_upwards [a, b] with w ha hb
  refine ⟨hb, fun l n i f => ?_⟩
  obtain ⟨e, rfl⟩ := every_all l
  have t := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖f‖) (ha e) (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at t
  have u : Tendsto (fun j => ENNReal.ofReal |defect ((S j).law (N j) w : Measure (Sheet (Block r))) (Bulk.mono (every r e)) i f|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (Eventually.of_forall fun _ => bot_le)
      ((eventually_ge_atTop e).mono fun j hj => (S j).gap_le (hN j e hj).1 hb i f)
  have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp u
  simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at v
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr v
end Projection.Gibbs
#print axioms Projection.Gibbs.Series.fit
#print axioms Projection.Gibbs.fits
