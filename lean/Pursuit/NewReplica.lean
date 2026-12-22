import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
/-! The insertion identity for one new replica, tested against a function of the new entry.
The functions that satisfy it form a closed linear space, and the identity for all continuous
functions gives the identity for events. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Clock.Bulk
variable {X : Type} [MetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- An infinite array of overlaps with values in `X`. -/
abbrev Sheet (X : Type) := ℕ → ℕ → X

/-- The overlaps of the first `n` replicas. -/
def pan (n : ℕ) (R : Sheet X) : Fin n × Fin n → X := fun z => R z.1 z.2

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem at_meas (i j : ℕ) : Measurable fun R : Sheet X => R i j := (measurable_pi_apply j).comp (measurable_pi_apply i)

omit [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] in
theorem pan_meas (n : ℕ) : Measurable (pan (X := X) n) := measurable_pi_lambda _ fun z => at_meas z.1 z.2

/-- **The identity for one new replica.** -/
def Fresh (Q : Measure (Sheet X)) (φ : X → ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → X) →ᵇ ℝ),
    (n:ℝ) * ∫ R, f (pan n R) * φ (R i n) ∂Q = (∫ R, f (pan n R) ∂Q) * (∫ R, φ (R 0 1) ∂Q) +
      ∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * φ (R i j) ∂Q

variable {Q : Measure (Sheet X)} [IsProbabilityMeasure Q] {K : Set X}

/-- All overlaps of different replicas lie in `K`. -/
def Inside (Q : Measure (Sheet X)) (K : Set X) : Prop := ∀ᵐ R ∂Q, ∀ i j : ℕ, i ≠ j → R i j ∈ K

theorem Inside.int (h : Inside Q K) (hK : IsCompact K) {φ : X → ℝ} (hφ : Continuous φ) {n : ℕ}
    (f : (Fin n × Fin n → X) →ᵇ ℝ) {i j : ℕ} (hij : i ≠ j) : Integrable (fun R => f (pan n R) * φ (R i j)) Q := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  refine Integrable.of_bound ((f.continuous.measurable.comp (pan_meas n)).mul
    (hφ.measurable.comp (at_meas i j))).aestronglyMeasurable (‖f‖ * C) ?_
  filter_upwards [h] with R hR
  rw [norm_mul]
  exact mul_le_mul (f.norm_coe_le_norm _) (hC _ (hR i j hij)) (norm_nonneg _) (norm_nonneg _)

theorem Inside.int_one (h : Inside Q K) (hK : IsCompact K) {φ : X → ℝ} (hφ : Continuous φ) :
    Integrable (fun R => φ (R 0 1)) Q := by
  simpa using h.int hK hφ (n := 0) (BoundedContinuousFunction.const _ 1) (i := 0) (j := 1) (by decide)

theorem Fresh.add (h : Inside Q K) (hK : IsCompact K) {φ ψ : X → ℝ} (hφ : Continuous φ) (hψ : Continuous ψ)
    (a : Fresh Q φ) (b : Fresh Q ψ) : Fresh Q fun x => φ x + ψ x := by
  intro n i f
  have e (k : ℕ) (hk : (i:ℕ) ≠ k) : ∫ R, f (pan n R) * (φ (R i k) + ψ (R i k)) ∂Q =
      (∫ R, f (pan n R) * φ (R i k) ∂Q) + ∫ R, f (pan n R) * ψ (R i k) ∂Q := by
    simp_rw [mul_add]
    exact integral_add (h.int hK hφ f hk) (h.int hK hψ f hk)
  rw [e n i.isLt.ne, integral_add (h.int_one hK hφ) (h.int_one hK hψ), mul_add, a n i f, b n i f]
  have s : (∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * (φ (R i j) + ψ (R i j)) ∂Q) =
      (∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * φ (R i j) ∂Q) +
        ∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * ψ (R i j) ∂Q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · simp only [if_pos hj, add_zero]
    · simp only [if_neg hj]; exact e j fun h => hj (Fin.ext h)
  rw [s]; ring

omit [SecondCountableTopology X] [BorelSpace X] [IsProbabilityMeasure Q] in
theorem Fresh.smul {φ : X → ℝ} (a : Fresh Q φ) (c : ℝ) : Fresh Q fun x => c * φ x := by
  intro n i f
  have e (k : ℕ) : ∫ R, f (pan n R) * (c * φ (R i k)) ∂Q = c * ∫ R, f (pan n R) * φ (R i k) ∂Q := by
    rw [← integral_const_mul]; congr 1; ext R; ring
  simp_rw [e]
  rw [integral_const_mul, mul_left_comm, a n i f, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The continuous functions with the identity, as a linear space. -/
def Inside.space (h : Inside Q K) (hK : IsCompact K) : Submodule ℝ C(X, ℝ) where
  carrier := {φ | Fresh Q φ}
  add_mem' := fun {a b} ha hb => Fresh.add h hK a.continuous b.continuous ha hb
  zero_mem' := fun n i f => by simp
  smul_mem' := fun c φ hφ => Fresh.smul hφ c

/-- A uniform limit on `K` keeps the identity. -/
theorem Fresh.close (h : Inside Q K) (hK : IsCompact K) {φ : X → ℝ} (hφ : Continuous φ)
    (H : ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Continuous g ∧ Fresh Q g ∧ ∀ x ∈ K, |g x - φ x| ≤ ε) : Fresh Q φ := by
  choose g gc gf gb using fun m : ℕ => H (1 / ((m:ℝ) + 1)) (by positivity)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  have z : Tendsto (fun m : ℕ => 1 / ((m:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim (n : ℕ) (f : (Fin n × Fin n → X) →ᵇ ℝ) (i j : ℕ) (hij : i ≠ j) :
      Tendsto (fun m => ∫ R, f (pan n R) * g m (R i j) ∂Q) atTop (𝓝 (∫ R, f (pan n R) * φ (R i j) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ * (C + 1)) (fun m => ?_) (integrable_const _) (fun m => ?_) ?_
    · exact ((f.continuous.measurable.comp (pan_meas n)).mul ((gc m).measurable.comp (at_meas i j))).aestronglyMeasurable
    · filter_upwards [h] with R hR
      rw [norm_mul]
      refine mul_le_mul (f.norm_coe_le_norm _) ?_ (norm_nonneg _) (norm_nonneg _)
      have h1 := gb m _ (hR i j hij)
      have h2 := hC _ (hR i j hij)
      have h3 : 1 / ((m:ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [Real.norm_eq_abs] at h2 ⊢
      have h4 := abs_add_le (g m (R i j) - φ (R i j)) (φ (R i j))
      rw [sub_add_cancel] at h4
      linarith
    · filter_upwards [h] with R hR
      refine Tendsto.const_mul _ (tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) (fun m => ?_) z))
      rw [Real.dist_eq]; exact gb m _ (hR i j hij)
  intro n i f
  have l := (lim n f i n i.isLt.ne).const_mul (n:ℝ)
  have r1 := lim 0 (BoundedContinuousFunction.const _ 1) 0 1 (by decide)
  simp only [BoundedContinuousFunction.const_apply, one_mul] at r1
  have r2 : Tendsto (fun m => ∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * g m (R i j) ∂Q) atTop
      (𝓝 (∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * φ (R i j) ∂Q)) := by
    refine tendsto_finsetSum _ fun j _ => ?_
    by_cases hj : i = j
    · simp [hj]
    · simp only [if_neg hj]; exact lim n f i j fun h => hj (Fin.ext h)
  exact tendsto_nhds_unique l (((r1.const_mul _).add r2).congr fun m => (gf m n i f).symm)

/-- **The identity for events.** -/
theorem event {Y : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {T : X → Y} (hT : Continuous T)
    (H : ∀ ψ : Y →ᵇ ℝ, Fresh Q fun x => ψ (T x)) {n : ℕ} (i : Fin n) {A : Set (Fin n × Fin n → X)} (hA : MeasurableSet A)
    {E : Set Y} (hE : MeasurableSet E) :
    (n:ℝ≥0∞) * Q {R | pan n R ∈ A ∧ T (R i n) ∈ E} = Q {R | pan n R ∈ A} * Q {R | T (R 0 1) ∈ E} +
      ∑ j : Fin n, if i = j then 0 else Q {R | pan n R ∈ A ∧ T (R i j) ∈ E} := by
  have mT (j k : ℕ) : Measurable fun R : Sheet X => T (R j k) := hT.measurable.comp (at_meas j k)
  have mp (k : ℕ) : Measurable fun R : Sheet X => (pan n R, T (R i k)) := (pan_meas n).prodMk (mT i k)
  set m1 : Measure ((Fin n × Fin n → X) × Y) := (n:ℝ≥0∞) • Q.map fun R => (pan n R, T (R i n)) with h1
  set s : Fin n → Measure ((Fin n × Fin n → X) × Y) := fun j =>
    if i = j then 0 else Q.map fun R => (pan n R, T (R i j)) with hs
  have fs (j : Fin n) : IsFiniteMeasure (s j) := by simp only [hs]; split_ifs <;> infer_instance
  have fS : IsFiniteMeasure (∑ j, s j) :=
    Finset.sum_induction _ IsFiniteMeasure (fun _ _ _ _ => inferInstance) inferInstance fun j _ => fs j
  have f1 : IsFiniteMeasure m1 := Measure.smul_finite _ (ENNReal.natCast_ne_top n)
  have pp : IsProbabilityMeasure (Q.map (pan n)) := Measure.isProbabilityMeasure_map (pan_meas n).aemeasurable
  have pt : IsProbabilityMeasure (Q.map fun R => T (R 0 1)) := Measure.isProbabilityMeasure_map (mT 0 1).aemeasurable
  have main : m1 = (Q.map (pan n)).prod (Q.map fun R => T (R 0 1)) + ∑ j, s j := by
    refine Measure.ext_of_integral_mul_boundedContinuousFunction fun f g => ?_
    have sm : StronglyMeasurable fun p : (Fin n × Fin n → X) × Y => f p.1 * g p.2 :=
      ((f.continuous.measurable.comp measurable_fst).mul (g.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    have ig (m : Measure ((Fin n × Fin n → X) × Y)) [IsFiniteMeasure m] : Integrable (fun p => f p.1 * g p.2) m := by
      refine Integrable.of_bound sm.aestronglyMeasurable (‖f‖ * ‖g‖) (Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    rw [integral_add_measure (ig _) (ig _), integral_finsetSum_measure fun j _ => ig (s j), h1, integral_smul_measure,
      integral_map (mp n).aemeasurable sm.aestronglyMeasurable, integral_prod_mul,
      integral_map (pan_meas n).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map (mT 0 1).aemeasurable g.continuous.measurable.aestronglyMeasurable, ENNReal.toReal_natCast, smul_eq_mul]
    refine (H g n i f).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : i = j
    · simp [hs, hj]
    · simp only [hs, if_neg hj]
      rw [integral_map (mp j).aemeasurable sm.aestronglyMeasurable]
  have h2 := congrArg (fun m : Measure ((Fin n × Fin n → X) × Y) => m (A ×ˢ E)) main
  simp only [h1, Measure.smul_apply, smul_eq_mul, Measure.add_apply, Measure.finsetSum_apply, Measure.prod_prod] at h2
  rw [Measure.map_apply (mp n) (hA.prod hE), Measure.map_apply (pan_meas n) hA, Measure.map_apply (mT 0 1) hE] at h2
  refine h2.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : i = j
  · simp [hs, hj]
  · simp only [hs, if_neg hj]
    rw [Measure.map_apply (mp j) (hA.prod hE)]
    rfl
end Projection.Clock.Bulk
#print axioms Projection.Clock.Bulk.Fresh.close
#print axioms Projection.Clock.Bulk.event
