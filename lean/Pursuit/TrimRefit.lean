import Pursuit.TrimRows
import Pursuit.TrimCount
import Pursuit.TrimSelect
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
/-! Refitting. A projection is chosen from the kept rows only. The deleted
rows are independent of the choice, so their energy is small with
probability at least one half. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
section general
variable {T : Type*} [MeasurableSpace T] [PseudoEMetricSpace T] [OpensMeasurableSpace T]
  [SecondCountableTopology T] [StandardBorelSpace T] {ι : Type*} [Fintype ι] [Nonempty ι]

theorem W2_emp_sup (ν : Measure T) {w v : ι → T} {D : ℝ≥0∞} (h : ∀ i, edist (w i) (v i) ≤ D) :
    W2 (emp w) ν ≤ D + W2 (emp v) ν := by
  refine (W2_emp_change ν w v).trans (add_le_add ?_ le_rfl)
  calc ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, edist (w i) (v i) ^ 2) ^ (1 / 2 : ℝ)
      ≤ ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ _i : ι, D ^ 2) ^ (1 / 2 : ℝ) := by
        refine ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _) (by norm_num)
        exact pow_le_pow_left' (h i) 2
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, card_inv_mul inferInstance,
          one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem W2sq_emp_const (ν : Measure T) [IsProbabilityMeasure ν] (w : ι → T) :
    W2sq (emp w) ν ≤ (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, edist (w i) y ^ 2 ∂ν := by
  let κ : Family ι ν := ⟨fun _ => ν, fun _ => inferInstance, by
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
      card_inv_mul inferInstance, one_smul]⟩
  exact W2sq_emp_le κ w

theorem moment_shift (ν : Measure T) [IsProbabilityMeasure ν] (x o : T) :
    ∫⁻ y, edist x y ^ 2 ∂ν ≤ 2 * edist x o ^ 2 + 2 * ∫⁻ y, edist y o ^ 2 ∂ν := by
  have hm : Measurable (fun y : T => edist y o ^ 2) := (measurable_id.edist measurable_const).pow_const 2
  calc ∫⁻ y, edist x y ^ 2 ∂ν ≤ ∫⁻ y, (2 * edist x o ^ 2 + 2 * edist y o ^ 2) ∂ν :=
        lintegral_mono fun y => edist_sq_le x y o
    _ = _ := by rw [lintegral_add_left measurable_const, lintegral_const_mul _ hm]; simp
end general

variable {E F Θ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]

instance joint_proper : ProperSpace (WithLp 2 (Θ × F)) := FiniteDimensional.proper ℝ _
instance maps_proper : ProperSpace (E →L[ℝ] F) := FiniteDimensional.proper ℝ _

/-- Smallest transport error over the allowed projections. -/
def fit {ι : Type*} [Fintype ι] (θ : ι → Θ) (𝒬 : Set (E →L[ℝ] F)) (ν : Measure (WithLp 2 (Θ × F)))
    (X : ι → E) : ℝ≥0∞ := ⨅ Q ∈ 𝒬, W2 (emp (fitted θ Q X)) ν

section
variable {ι : Type*} [Fintype ι] [Nonempty ι]

theorem contraction_edist {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) (x y : E) : edist (A x) (A y) ≤ edist x y := by
  have h : LipschitzWith 1 A := A.lipschitz.weaken (by exact_mod_cast hA)
  simpa using h x y

theorem fitted_rows_continuous (θ : ι → Θ) {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1)
    (ν : Measure (WithLp 2 (Θ × F))) : Continuous (fun X : ι → E => W2sq (emp (fitted θ A X)) ν) := by
  have : Continuous (fun X : ι → E => W2 (emp (fitted θ A X)) ν) := by
    refine continuous_of_le_add_edist 1 ENNReal.one_ne_top fun X Y => ?_
    rw [one_mul, add_comm]
    refine W2_emp_sup ν fun i => ?_
    rw [fitted_edist]
    exact (contraction_edist hA _ _).trans (edist_le_pi_edist X Y i)
  simp_rw [← W2_sq]
  exact (ENNReal.continuous_pow 2).comp this

theorem fitted_map_continuous (θ : ι → Θ) (ν : Measure (WithLp 2 (Θ × F))) (X : ι → E) :
    Continuous (fun A : E →L[ℝ] F => W2sq (emp (fitted θ A X)) ν) := by
  have : Continuous (fun A : E →L[ℝ] F => W2 (emp (fitted θ A X)) ν) := by
    refine continuous_of_le_add_edist (∑ i, ‖X i‖ₑ) (by simp) fun A B => ?_
    rw [add_comm]
    refine W2_emp_sup ν fun i => ?_
    rw [fitted_edist, edist_eq_enorm_sub, edist_eq_enorm_sub, ← sub_apply, mul_comm]
    refine ((A - B).le_opENorm (X i)).trans (mul_le_mul_right ?_ _)
    exact Finset.single_le_sum (f := fun i => ‖X i‖ₑ) (fun _ _ => zero_le) (Finset.mem_univ i)
  simp_rw [← W2_sq]
  exact (ENNReal.continuous_pow 2).comp this

theorem fit_change (θ : ι → Θ) {𝒬 : Set (E →L[ℝ] F)} (hQ : ∀ Q ∈ 𝒬, ‖Q‖ ≤ 1)
    (ν : Measure (WithLp 2 (Θ × F))) (X Y : ι → E) :
    fit θ 𝒬 ν X ≤ ((Fintype.card ι : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * edist (toLp 2 X) (toLp 2 Y) +
      fit θ 𝒬 ν Y := by
  rw [fit, fit, ENNReal.add_iInf₂]
  refine le_iInf₂ fun Q h => (iInf₂_le Q h).trans ?_
  refine (W2_emp_change ν _ (fitted θ Q Y)).trans (add_le_add ?_ le_rfl)
  rw [PiLp.edist_eq_of_L2, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  refine ENNReal.rpow_le_rpow (mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _) (by norm_num)
  rw [fitted_edist]
  exact pow_le_pow_left' (contraction_edist (hQ Q h) _ _) 2

theorem fit_ne_top (θ : ι → Θ) {𝒬 : Set (E →L[ℝ] F)} (hne : 𝒬.Nonempty)
    (ν : Measure (WithLp 2 (Θ × F))) [IsProbabilityMeasure ν] (hν : ∫⁻ y, edist y 0 ^ 2 ∂ν ≠ ⊤)
    (X : ι → E) : fit θ 𝒬 ν X ≠ ⊤ := by
  obtain ⟨Q, hQ⟩ := hne
  refine ne_top_of_le_ne_top ?_ (iInf₂_le Q hQ)
  refine ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top ?_ (W2sq_emp_const ν _))
  refine ENNReal.mul_ne_top (by simp) (ENNReal.sum_ne_top.mpr fun i _ => ?_)
  refine ne_top_of_le_ne_top ?_ (moment_shift ν _ 0)
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (edist_ne_top _ _)),
    ENNReal.mul_ne_top (by simp) hν⟩
end

theorem rows_energy_part {n : ℕ} (S : Finset (Fin n)) {A : E →L[ℝ] F} (hA : ‖A‖ ≤ 1) :
    ∫⁻ X, ∑ i ∈ S, ‖A (X i)‖ₑ ^ 2 ∂(rows (Fin n) E) ≤ S.card * Module.finrank ℝ F := by
  have hm : Measurable (fun x : E => ‖A x‖ₑ ^ 2) := (A.continuous.measurable.enorm).pow_const 2
  have hi (i : Fin n) : Measurable (fun X : Fin n → E => ‖A (X i)‖ₑ ^ 2) := hm.comp (measurable_pi_apply i)
  rw [lintegral_finsetSum _ fun i _ => hi i]
  have (i : Fin n) : ∫⁻ X, ‖A (X i)‖ₑ ^ 2 ∂(rows (Fin n) E) = ∫⁻ x, ‖A x‖ₑ ^ 2 ∂(stdGaussian E) :=
    (measurePreserving_eval (fun _ : Fin n => stdGaussian E) i).lintegral_comp hm
  simp_rw [this]
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_right (energy_le hA) _

theorem half_of_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {A : Set Ω}
    (hA : MeasurableSet A) (h : μ Aᶜ ≤ 2⁻¹) : 2⁻¹ ≤ μ A := by
  have e := prob_add_prob_compl (μ := μ) hA
  have : (2⁻¹ : ℝ≥0∞) + 2⁻¹ ≤ μ A + 2⁻¹ := by
    rw [ENNReal.inv_two_add_inv_two, ← e]; exact add_le_add le_rfl h
  exact (ENNReal.add_le_add_iff_right (by simp)).mp this

/-- Error allowed after refitting. -/
def slack (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] (ε : ℝ) (m M : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * ε) + (2 * m + ENNReal.ofReal (4 * (Module.finrank ℝ F + 1) * ε) +
    2 * (ENNReal.ofReal ε * M))

variable {n : ℕ}

theorem refit_one (hn : n ≠ 0) (θ : Fin n → Θ) {𝒬 : Set (E →L[ℝ] F)} (hne : 𝒬.Nonempty)
    (hQ : ∀ Q ∈ 𝒬, ‖Q‖ ≤ 1) (ν : Measure (WithLp 2 (Θ × F))) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {m : ℝ≥0∞} {S : Finset (Fin n)} (hS : S.Nonempty) (hc : (Sᶜ.card : ℝ) ≤ ε * n)
    (hm : (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ‖θ i‖ₑ ^ 2 ≤ m) :
    rows (Fin n) E {X | ∃ Q ∈ 𝒬, W2sq (emp fun i : S => fitted θ Q X i) ν ≤ ENNReal.ofReal ε} ≤
      2 * rows (Fin n) E {X | fit θ 𝒬 ν X ^ 2 ≤ slack F ε m (∫⁻ y, edist y 0 ^ 2 ∂ν)} := by
  have : Nonempty S := hS.to_subtype
  have : Nonempty 𝒬 := hne.to_subtype
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  set r : ℝ := (Module.finrank ℝ F : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  let rS (X : Fin n → E) (i : S) : E := X i
  let rC (X : Fin n → E) (i : (Sᶜ : Finset (Fin n))) : E := X i
  have mS : Measurable rS := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have mC : Measurable rC := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have ind : IndepFun rS rC (rows (Fin n) E) := by
    have h := iIndepFun_pi (μ := fun _ : Fin n => stdGaussian E) (X := fun _ x => x)
      fun _ => aemeasurable_id
    exact h.indepFun_finset S Sᶜ disjoint_compl_right fun i => measurable_pi_apply i
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq 𝒬
  let θS (i : S) : Θ := θ i
  let B (k : ℕ) : Set (S → E) := {Y | W2sq (emp (fitted θS (u k : E →L[ℝ] F) Y)) ν < ENNReal.ofReal (2 * ε)}
  let C (k : ℕ) : Set ((Sᶜ : Finset (Fin n)) → E) :=
    {Z | ∑ i, ‖(u k : E →L[ℝ] F) (Z i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (r + 1) * (ε * n))}
  have hB (k) : MeasurableSet (B k) :=
    (isOpen_lt (fitted_rows_continuous θS (hQ _ (u k).2) ν) continuous_const).measurableSet
  have hCm (k) : Measurable (fun Z : (Sᶜ : Finset (Fin n)) → E => ∑ i, ‖(u k : E →L[ℝ] F) (Z i)‖ₑ ^ 2) :=
    Finset.measurable_sum _ fun i _ =>
      (((u k : E →L[ℝ] F).continuous.measurable.comp (measurable_pi_apply i)).enorm).pow_const 2
  have hC (k) : MeasurableSet (C k) := measurableSet_le (hCm k) measurable_const
  have ht : 0 < 2 * (r + 1) * (ε * n) := by positivity
  have hp (k) : 2⁻¹ ≤ rows (Fin n) E (rC ⁻¹' C k) := by
    refine half_of_compl (mC (hC k)) ?_
    have hsub : (rC ⁻¹' C k)ᶜ ⊆ {X | ENNReal.ofReal (2 * (r + 1) * (ε * n)) ≤
        ∑ i, ‖(u k : E →L[ℝ] F) (rC X i)‖ₑ ^ 2} := fun X hX => (not_le.mp (show ¬ ∑ i, ‖(u k : E →L[ℝ] F) (rC X i)‖ₑ ^ 2 ≤ _ from hX)).le
    refine (measure_mono hsub).trans ((meas_ge_le_lintegral_div ((hCm k).comp mC).aemeasurable
      (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).trans ?_)
    have e : ∫⁻ X, ∑ i, ‖(u k : E →L[ℝ] F) (rC X i)‖ₑ ^ 2 ∂(rows (Fin n) E) ≤
        ENNReal.ofReal (Sᶜ.card * r) := by
      have := rows_energy_part (E := E) Sᶜ (hQ _ (u k).2)
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
      · refine lintegral_congr fun X => ?_
        exact Finset.sum_coe_sort Sᶜ fun i => ‖(u k : E →L[ℝ] F) (X i)‖ₑ ^ 2
      · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, hr, ENNReal.ofReal_natCast]
    refine (ENNReal.div_le_div_right e _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos ht, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
      rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp]
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_iff₀ ht]
    have : (Sᶜ.card : ℝ) * r ≤ ε * n * r := mul_le_mul_of_nonneg_right hc hr0
    nlinarith [mul_pos hε hn0]
  have key := select ind mS mC hB hC hp
  have h₁ : {X | ∃ Q ∈ 𝒬, W2sq (emp fun i : S => fitted θ Q X i) ν ≤ ENNReal.ofReal ε} ⊆
      ⋃ k, rS ⁻¹' B k := by
    rintro X ⟨Q, hQ', hX⟩
    have ho : IsOpen {A : 𝒬 | W2sq (emp (fitted θS (A : E →L[ℝ] F) (rS X))) ν < ENNReal.ofReal (2 * ε)} :=
      isOpen_lt ((fitted_map_continuous θS ν (rS X)).comp continuous_subtype_val) continuous_const
    obtain ⟨k, hk⟩ := hu.exists_mem_open ho ⟨⟨Q, hQ'⟩, lt_of_le_of_lt hX
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))⟩
    exact mem_iUnion.mpr ⟨k, hk⟩
  have h₂ : ⋃ k, rS ⁻¹' B k ∩ rC ⁻¹' C k ⊆
      {X | fit θ 𝒬 ν X ^ 2 ≤ slack F ε m (∫⁻ y, edist y 0 ^ 2 ∂ν)} := by
    refine iUnion_subset fun k X hX => ?_
    obtain ⟨hb, hcX⟩ := hX
    set M := ∫⁻ y, edist y (0 : WithLp 2 (Θ × F)) ^ 2 ∂ν
    set A : E →L[ℝ] F := (u k : E →L[ℝ] F) with hA
    have hfit : fit θ 𝒬 ν X ^ 2 ≤ W2sq (emp (fitted θ A X)) ν := by
      rw [← W2_sq]; exact pow_le_pow_left' (iInf₂_le A (u k).2) 2
    refine hfit.trans ((W2sq_emp_split _ S hS).trans (add_le_add (show _ from hb.le) ?_))
    have hE : ∑ i ∈ Sᶜ, ‖A (X i)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * (r + 1) * (ε * n)) := by
      rw [← Finset.sum_coe_sort Sᶜ fun i => ‖A (X i)‖ₑ ^ 2]; exact hcX
    have hni : (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n:ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hn0, ENNReal.ofReal_natCast]
    rw [Fintype.card_fin]
    calc (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ∫⁻ y, edist (fitted θ A X i) y ^ 2 ∂ν
        ≤ (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, (2 * (‖θ i‖ₑ ^ 2 + ‖A (X i)‖ₑ ^ 2) + 2 * M) := by
          refine mul_le_mul_right (Finset.sum_le_sum fun i _ => ?_) _
          rw [← fitted_energy]
          exact moment_shift ν _ 0
      _ = 2 * ((n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ‖θ i‖ₑ ^ 2) + 2 * ((n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ‖A (X i)‖ₑ ^ 2) +
            2 * ((n : ℝ≥0∞)⁻¹ * Sᶜ.card * M) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
            nsmul_eq_mul]
          ring
      _ ≤ 2 * m + ENNReal.ofReal (4 * (r + 1) * ε) + 2 * (ENNReal.ofReal ε * M) := by
          refine add_le_add (add_le_add (mul_le_mul_right hm _) ?_) (mul_le_mul_right (mul_le_mul_left ?_ _) _)
          · refine (mul_le_mul_right (mul_le_mul_right hE _) _).trans (le_of_eq ?_)
            rw [hni, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; field_simp; ring
          · rw [hni, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            rw [inv_mul_le_iff₀ hn0]; linarith
  calc _ ≤ rows (Fin n) E (⋃ k, rS ⁻¹' B k) := measure_mono h₁
    _ = 2 * (2⁻¹ * rows (Fin n) E (⋃ k, rS ⁻¹' B k)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    _ ≤ _ := mul_le_mul_right (key.trans (measure_mono h₂)) _

/-- Refitting over all small deletion sets. -/
theorem refit (hn : n ≠ 0) (θ : Fin n → Θ) {𝒬 : Set (E →L[ℝ] F)} (hne : 𝒬.Nonempty)
    (hQ : ∀ Q ∈ 𝒬, ‖Q‖ ≤ 1) (ν : Measure (WithLp 2 (Θ × F))) [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε)
    {m : ℝ≥0∞} (hm : ∀ S : Finset (Fin n), (Sᶜ.card : ℝ) ≤ ε * n →
      (n : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ‖θ i‖ₑ ^ 2 ≤ m) :
    rows (Fin n) E {X | ∃ Q ∈ 𝒬, ∃ S : Finset (Fin n), S.Nonempty ∧ (Sᶜ.card : ℝ) ≤ ε * n ∧
        W2sq (emp fun i : S => fitted θ Q X i) ν ≤ ENNReal.ofReal ε} ≤
      (keeps n ε).card * (2 * rows (Fin n) E
        {X | fit θ 𝒬 ν X ^ 2 ≤ slack F ε m (∫⁻ y, edist y 0 ^ 2 ∂ν)}) := by
  let R (S : Finset (Fin n)) : Set (Fin n → E) :=
    {X | S.Nonempty ∧ ∃ Q ∈ 𝒬, W2sq (emp fun i : S => fitted θ Q X i) ν ≤ ENNReal.ofReal ε}
  have hsub : {X : Fin n → E | ∃ Q ∈ 𝒬, ∃ S : Finset (Fin n), S.Nonempty ∧ (Sᶜ.card : ℝ) ≤ ε * n ∧
      W2sq (emp fun i : S => fitted θ Q X i) ν ≤ ENNReal.ofReal ε} ⊆ ⋃ S ∈ keeps n ε, R S := by
    rintro X ⟨Q, hQ', S, hS, hc, hX⟩
    exact mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hS, Q, hQ', hX⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun S hS => ?_
  have hc := (Finset.mem_filter.mp hS).2
  by_cases hSn : S.Nonempty
  · refine (measure_mono fun X hX => ?_).trans (refit_one hn θ hne hQ ν hε hSn hc (hm S hc))
    exact hX.2
  · have : R S = ∅ := by ext X; simp [R, hSn]
    rw [this, measure_empty]; exact zero_le

end Projection.Law
#print axioms Projection.Law.fit_change
#print axioms Projection.Law.refit
