import Pursuit.TrimRefit
/-! Two inputs of the trimming lemma: the energy of the marks on a small set
of rows, and concentration of the fitting error. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

theorem mark_energy {T : Type*} [MeasurableSpace T] [PseudoEMetricSpace T] [OpensMeasurableSpace T]
    [SecondCountableTopology T] [StandardBorelSpace T] {n : ℕ} (hn : n ≠ 0) (w : Fin n → T)
    (ν : Measure T) (o : T) (R : ℝ≥0∞) {ε : ℝ} {S : Finset (Fin n)} (hS : (S.card : ℝ) ≤ ε * n) :
    (n : ℝ≥0∞)⁻¹ * ∑ i ∈ S, edist (w i) o ^ 2 ≤ 2 * W2sq (emp w) ν +
      2 * (ENNReal.ofReal ε * R ^ 2 + ∫⁻ y in {y | R < edist y o}, edist y o ^ 2 ∂ν) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hset : MeasurableSet {y : T | R < edist y o} :=
    measurableSet_lt measurable_const (measurable_id.edist measurable_const)
  have hq : Measurable (fun y : T => edist y o ^ 2) := (measurable_id.edist measurable_const).pow_const 2
  rw [W2sq, ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  simp_rw [ENNReal.mul_iInf_of_ne two_ne_zero ENNReal.ofNat_ne_top]
  rw [ENNReal.iInf₂_add]
  refine le_iInf₂ fun π hπ => ?_
  obtain ⟨κ, hκ⟩ := exists_family hπ
  rw [hκ]
  let q : T → ℝ≥0∞ := ({y : T | R < edist y o}).indicator fun y => edist y o ^ 2
  have hqm : Measurable q := hq.indicator hset
  have hq_le (y : T) : edist y o ^ 2 ≤ R ^ 2 + q y := by
    by_cases h : R < edist y o
    · simp only [q, indicator_of_mem (show y ∈ {y : T | R < edist y o} from h)]; exact le_add_self
    · exact (pow_le_pow_left' (not_lt.mp h) 2).trans le_self_add
  have hav : ∫⁻ y in {y | R < edist y o}, edist y o ^ 2 ∂ν = (n : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, q y ∂(κ.law i) := by
    have e := congrArg (fun m : Measure T => ∫⁻ y, q y ∂m) κ.average
    simp only [lintegral_smul_measure, lintegral_finsetSum_measure, Fintype.card_fin, smul_eq_mul] at e
    rw [e, lintegral_indicator hset]
  have one (i : Fin n) : edist (w i) o ^ 2 ≤
      2 * (∫⁻ y, edist (w i) y ^ 2 ∂(κ.law i)) + 2 * (R ^ 2 + ∫⁻ y, q y ∂(κ.law i)) := by
    have hd : Measurable (fun y : T => edist (w i) y ^ 2) := (measurable_const.edist measurable_id).pow_const 2
    calc edist (w i) o ^ 2 = ∫⁻ _, edist (w i) o ^ 2 ∂(κ.law i) := by simp
      _ ≤ ∫⁻ y, (2 * edist (w i) y ^ 2 + 2 * (R ^ 2 + q y)) ∂(κ.law i) := by
          refine lintegral_mono fun y => (edist_sq_le (w i) o y).trans ?_
          rw [edist_comm o y]
          exact add_le_add le_rfl (mul_le_mul_right (hq_le y) _)
      _ = _ := by
          rw [lintegral_add_left (hd.const_mul 2), lintegral_const_mul _ hd,
            lintegral_const_mul _ (show Measurable fun y => R ^ 2 + q y from measurable_const.add hqm),
            lintegral_add_left measurable_const]
          simp
  have hcard : (n : ℝ≥0∞)⁻¹ * S.card ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_inv_of_pos hn0, ← ENNReal.ofReal_natCast S.card,
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hn0]; linarith
  calc (n : ℝ≥0∞)⁻¹ * ∑ i ∈ S, edist (w i) o ^ 2
      ≤ (n : ℝ≥0∞)⁻¹ * ∑ i ∈ S, (2 * (∫⁻ y, edist (w i) y ^ 2 ∂(κ.law i)) +
          2 * (R ^ 2 + ∫⁻ y, q y ∂(κ.law i))) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => one i) _
    _ = 2 * ((n : ℝ≥0∞)⁻¹ * ∑ i ∈ S, ∫⁻ y, edist (w i) y ^ 2 ∂(κ.law i)) +
          2 * ((n : ℝ≥0∞)⁻¹ * S.card * R ^ 2 + (n : ℝ≥0∞)⁻¹ * ∑ i ∈ S, ∫⁻ y, q y ∂(κ.law i)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
          Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ _ := by
        rw [hav, Family.cost, Fintype.card_fin]
        gcongr
        · exact Finset.subset_univ S
        · exact Finset.subset_univ S

variable {E F Θ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

/-- The fitting error concentrates around a constant at rate `n`. -/
theorem fit_tails {n : ℕ} (hn : n ≠ 0) (θ : Fin n → Θ) {𝒬 : Set (E →L[ℝ] F)} (hne : 𝒬.Nonempty)
    (hQ : ∀ Q ∈ 𝒬, ‖Q‖ ≤ 1) (ν : Measure (WithLp 2 (Θ × F))) [IsProbabilityMeasure ν]
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤) : ∃ e : ℝ, ∀ t : ℝ, 0 ≤ t →
      rows (Fin n) E {X | t ≤ (fit θ 𝒬 ν X).toReal - e} ≤
        ENNReal.ofReal (Real.exp (-(2 / Real.pi ^ 2 * t ^ 2 * n))) ∧
      rows (Fin n) E {X | t ≤ e - (fit θ 𝒬 ν X).toReal} ≤
        ENNReal.ofReal (Real.exp (-(2 / Real.pi ^ 2 * t ^ 2 * n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnn : (n : ℝ≥0) ≠ 0 := by exact_mod_cast hn
  let g (x : PiLp 2 fun _ : Fin n => E) : ℝ := (fit θ 𝒬 ν (ofLp x)).toReal
  let L : ℝ≥0 := (n : ℝ≥0)⁻¹ ^ (1 / 2 : ℝ)
  have hL2 : L ^ 2 = (n : ℝ≥0)⁻¹ := by
    rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]; norm_num
  have hLc : ((Fintype.card (Fin n) : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) = L := by
    rw [Fintype.card_fin, ENNReal.coe_rpow_of_nonneg _ (by norm_num), ENNReal.coe_inv hnn]; simp
  have hfin (x : PiLp 2 fun _ : Fin n => E) : fit θ 𝒬 ν (ofLp x) ≠ ⊤ := fit_ne_top θ hne ν hν _
  have step (x y : PiLp 2 fun _ : Fin n => E) : g x ≤ g y + L * dist x y := by
    have h := fit_change θ hQ ν (ofLp x) (ofLp y)
    rw [hLc, edist_dist] at h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top, hfin y⟩) h
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) (hfin y),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal dist_nonneg] at h'
    simpa [g, add_comm] using h'
  have hLip : LipschitzWith L g := LipschitzWith.of_le_add_mul L step
  have conc := gaussian_concentration hLip
  have hc : ((((Real.pi ^ 2 / 4).toNNReal * L ^ 2 : ℝ≥0)) : ℝ) = Real.pi ^ 2 / 4 * (n:ℝ)⁻¹ := by
    rw [hL2, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]; simp
  have hrate (t : ℝ) : -t ^ 2 / (2 * (Real.pi ^ 2 / 4 * (n:ℝ)⁻¹)) = -(2 / Real.pi ^ 2 * t ^ 2 * n) := by
    field_simp; ring
  have hmap (s : Set (PiLp 2 fun _ : Fin n => E)) :
      stdGaussian (PiLp 2 fun _ : Fin n => E) s = rows (Fin n) E (toLp 2 ⁻¹' s) := by
    rw [← rows_law]
    exact (MeasurableEquiv.toLp 2 (Fin n → E)).map_apply s
  have push {s : Set (PiLp 2 fun _ : Fin n => E)} {b : ℝ}
      (h : (stdGaussian (PiLp 2 fun _ : Fin n => E)).real s ≤ b) :
      rows (Fin n) E (toLp 2 ⁻¹' s) ≤ ENNReal.ofReal b := by
    rw [← hmap, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h
  refine ⟨∫ y, g y ∂(stdGaussian (PiLp 2 fun _ : Fin n => E)), fun t ht => ⟨?_, ?_⟩⟩
  · have h := conc.measure_ge_le ht
    rw [hc, hrate] at h
    exact push h
  · have h := conc.neg.measure_ge_le ht
    rw [hc, hrate] at h
    refine le_trans (measure_mono fun X hX => ?_) (push h)
    simp only [mem_preimage, mem_ofPred_eq, Pi.neg_apply, neg_sub]
    exact hX

end Projection.Law
#print axioms Projection.Law.mark_energy
#print axioms Projection.Law.fit_tails
