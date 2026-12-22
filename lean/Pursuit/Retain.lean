import Pursuit.SoftCouple
import Mathlib.Topology.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! A sample close to a law in the weak topology is close to it in quadratic
transport cost after deleting a small fraction of the observations. -/
open MeasureTheory Set Metric Filter
open scoped ENNReal Topology BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {T : Type*} [MeasurableSpace T] [MetricSpace T] [ProperSpace T] [BorelSpace T]

/-- Continuous cells of small diameter that cover a ball. -/
theorem exists_cells (o : T) (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (_ : Fintype J) (φ : J → T →ᵇ ℝ), (∀ j x, 0 ≤ φ j x) ∧ (∀ x, ∑ j, φ j x ≤ 1) ∧
      (∀ x ∈ closedBall o R, ∑ j, φ j x = 1) ∧ (∀ j x, φ j x ≠ 0 → dist x o ≤ R + 1) ∧
      ∀ j x y, φ j x ≠ 0 → φ j y ≠ 0 → dist x y ≤ δ := by
  obtain ⟨t, -, hf, hc⟩ := (isCompact_closedBall o R).finite_cover_balls (half_pos hδ)
  obtain ⟨n, e⟩ := hf.exists_equiv_fin
  obtain ⟨e⟩ := e
  let U (j : Fin n) : Set T := ball (e.symm j : T) (δ / 2) ∩ ball o (R + 1)
  have ho (j) : IsOpen (U j) := isOpen_ball.inter isOpen_ball
  have hcov : closedBall o R ⊆ ⋃ j, U j := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
    refine mem_iUnion.mpr ⟨e ⟨y, hy⟩, ⟨by simpa using hxy, ?_⟩⟩
    exact lt_of_le_of_lt (mem_closedBall.mp hx) (lt_add_one R)
  obtain ⟨f, hs⟩ := PartitionOfUnity.exists_isSubordinate isClosed_closedBall U ho hcov
  have hle (j x) : f j x ≤ 1 := f.le_one j x
  let φ (j : Fin n) : T →ᵇ ℝ := BoundedContinuousFunction.mkOfBound (f j) 1 (by
    intro x y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [f.nonneg j x, f.nonneg j y, hle j x, hle j y])
  have hval (j x) : φ j x = f j x := rfl
  have hmem {j x} (h : φ j x ≠ 0) : x ∈ U j := hs j (subset_tsupport _ h)
  refine ⟨Fin n, inferInstance, φ, fun j x => f.nonneg j x, ?_, ?_, ?_, ?_⟩
  · intro x
    have := f.sum_le_one x
    rwa [finsum_eq_sum_of_fintype] at this
  · intro x hx
    have := f.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this
  · intro j x h
    exact (mem_ball.mp (hmem h).2).le
  · intro j x y hx hy
    have h₁ := mem_ball.mp (hmem hx).1
    have h₂ := mem_ball.mp (hmem hy).1
    linarith [dist_triangle_right x y (e.symm j : T)]

/-- The tail integrals of a law with finite second moment tend to zero. -/
theorem tail_small (ν : Measure T) (o : T) (h : ∫⁻ y, edist y o ^ 2 ∂ν ≠ ⊤) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ R : ℝ, 1 ≤ R ∧ ∫⁻ y in {y | ENNReal.ofReal R < edist y o}, edist y o ^ 2 ∂ν ≤ η := by
  have hm : Measurable (fun y : T => edist y o ^ 2) := (measurable_id.edist measurable_const).pow_const 2
  have hs (n : ℕ) : MeasurableSet {y : T | ENNReal.ofReal (n + 1) < edist y o} :=
    measurableSet_lt measurable_const (measurable_id.edist measurable_const)
  have ht : Tendsto (fun n : ℕ => ∫⁻ y in {y | ENNReal.ofReal (n + 1) < edist y o}, edist y o ^ 2 ∂ν)
      atTop (𝓝 0) := by
    have e := tendsto_lintegral_of_dominated_convergence (μ := ν)
      (F := fun (n : ℕ) y => ({y | ENNReal.ofReal (n + 1) < edist y o}).indicator (fun y => edist y o ^ 2) y)
      (f := fun _ => 0) (fun y => edist y o ^ 2) (fun n => hm.indicator (hs n))
      (fun n => Eventually.of_forall fun y => indicator_le_self' (fun _ _ => zero_le) y) h
      (Eventually.of_forall fun y => ?_)
    · simpa [lintegral_indicator (hs _)] using e
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈dist y o⌉₊] with n hn
      rw [indicator_of_notMem]
      simp only [mem_ofPred_eq, not_lt, edist_dist]
      exact ENNReal.ofReal_le_ofReal ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hn))
  obtain ⟨n, hn⟩ := ((tendsto_order.mp ht).2 η hη).exists
  exact ⟨n + 1, by linarith [Nat.cast_nonneg (α := ℝ) n], hn.le⟩

theorem integral_emp {ι : Type*} [Fintype ι] (w : ι → T) (f : T →ᵇ ℝ) :
    ∫ x, f x ∂(emp w) = (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (w i) := by
  rw [emp, integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac]
  · intro i _
    exact f.integrable _

theorem ae_emp {ι : Type*} [Fintype ι] {w : ι → T} {o : T} {R : ℝ≥0∞} (h : ∀ i, edist (w i) o ≤ R) :
    ∀ᵐ x ∂(emp w), edist x o ≤ R := by
  rw [ae_iff, emp, Measure.smul_apply, Measure.finsetSum_apply]
  simp [h]

theorem lintegral_cell (μ : Measure T) [IsFiniteMeasure μ] (f : T →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (f.integrable μ) (Eventually.of_forall hf)).symm

/-- Weak closeness gives transport closeness after a small deletion. -/
theorem near_fit (ν : ProbabilityMeasure T) (o : T) (h : ∫⁻ y, edist y o ^ 2 ∂(ν : Measure T) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ U ∈ 𝓝 ν, ∀ (n : ℕ) (w : Fin n → T) (P : ProbabilityMeasure T), n ≠ 0 →
      (P : Measure T) = emp w → P ∈ U → ∃ S : Finset (Fin n), S.Nonempty ∧
        (Sᶜ.card : ℝ) ≤ ε * n ∧ W2sq (emp fun i : S => w i) (ν : Measure T) ≤ ENNReal.ofReal ε := by
  set η : ℝ := ε / 100 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨R, hR1, hR⟩ := tail_small (ν : Measure T) o h (ENNReal.ofReal_pos.mpr hη0)
  have hδ : 0 < Real.sqrt ε / 2 := by positivity
  obtain ⟨J, _, φ, h0, hle, hone, hball, hdiam⟩ := exists_cells o R hδ
  set N : ℝ := (Fintype.card J : ℝ) with hN
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  set R' : ℝ := R + 1 with hR'
  have hR'0 : 0 < R' := by linarith
  have hR'2 : 1 ≤ R' ^ 2 := by nlinarith
  set θ : ℝ := η / ((N + 1) * R' ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hNθR : N * θ * R' ^ 2 ≤ η := by
    have : N * θ * R' ^ 2 = η * (N / (N + 1)) := by rw [hθ]; field_simp
    rw [this]
    exact mul_le_of_le_one_right hη0.le ((div_le_one (by positivity)).mpr (by linarith))
  have hNθ : N * θ ≤ η := le_trans (le_mul_of_one_le_right (by positivity) hR'2) hNθR
  let U : Set (ProbabilityMeasure T) :=
    {μ | ∀ j, ∫ x, φ j x ∂(ν : Measure T) - θ < ∫ x, φ j x ∂(μ : Measure T)}
  have hU : U ∈ 𝓝 ν := by
    have : ∀ j, ∀ᶠ μ : ProbabilityMeasure T in 𝓝 ν,
        ∫ x, φ j x ∂(ν : Measure T) - θ < ∫ x, φ j x ∂(μ : Measure T) := fun j =>
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_id (x := 𝓝 ν)) (φ j)).eventually
        (lt_mem_nhds (by linarith))
    exact eventually_all.mpr this
  -- mass outside the ball
  have hset : MeasurableSet {y : T | ENNReal.ofReal R < edist y o} :=
    measurableSet_lt measurable_const (measurable_id.edist measurable_const)
  set κ : ℝ := (ν : Measure T).real {y | ENNReal.ofReal R < edist y o} with hκ
  have hκ0 : 0 ≤ κ := measureReal_nonneg
  have hκR : κ * R ^ 2 ≤ η := by
    have e : ENNReal.ofReal R ^ 2 * (ν : Measure T) {y | ENNReal.ofReal R < edist y o} ≤
        ENNReal.ofReal η := by
      refine le_trans ?_ hR
      rw [← setLIntegral_const]
      exact setLIntegral_mono ((measurable_id.edist measurable_const).pow_const 2)
        fun y hy => pow_le_pow_left' (show ENNReal.ofReal R < edist y o from hy).le 2
    rw [← ENNReal.ofReal_pow (by linarith), ← ofReal_measureReal (measure_ne_top _ _),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff hη0.le] at e
    linarith
  have hκR' : κ * R' ^ 2 ≤ 4 * η := by
    have : R' ^ 2 ≤ 4 * R ^ 2 := by rw [hR']; nlinarith
    nlinarith
  have hκη : κ ≤ 4 * η := le_trans (le_mul_of_one_le_right hκ0 hR'2) hκR'
  have hmass : 1 - κ ≤ ∑ j, ∫ x, φ j x ∂(ν : Measure T) := by
    rw [← integral_finsetSum _ fun j _ => (φ j).integrable _]
    have e : 1 - κ = ∫ x, (1 - ({y : T | ENNReal.ofReal R < edist y o}).indicator (fun _ => (1:ℝ)) x)
        ∂(ν : Measure T) := by
      rw [integral_sub (integrable_const _) ((integrable_const _).indicator hset),
        integral_indicator_const _ hset]
      simp [hκ]
    rw [e]
    refine integral_mono ((integrable_const _).sub ((integrable_const _).indicator hset))
      (integrable_finsetSum _ fun j _ => (φ j).integrable _) fun x => ?_
    by_cases hx : ENNReal.ofReal R < edist x o
    · simp only [indicator_of_mem (show x ∈ {y : T | ENNReal.ofReal R < edist y o} from hx), sub_self]
      exact Finset.sum_nonneg fun j _ => h0 j x
    · simp only [indicator_of_notMem (show x ∉ {y : T | ENNReal.ofReal R < edist y o} from hx), sub_zero]
      rw [hone x]
      rw [not_lt, edist_dist, ENNReal.ofReal_le_ofReal_iff (by linarith)] at hx
      exact hx
  refine ⟨U, hU, fun n w P hn hP hPU => ?_⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hfit (j) : ∫ x, φ j x ∂(ν : Measure T) - θ < (n:ℝ)⁻¹ * ∑ i, φ j (w i) := by
    have := hPU j
    rwa [hP, integral_emp, Fintype.card_fin] at this
  classical
  let S : Finset (Fin n) := Finset.univ.filter fun i => dist (w i) o ≤ R'
  have hout {i} (hi : i ∉ S) (j) : φ j (w i) = 0 := by
    by_contra hne
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hball j _ hne⟩)
  have hcount : (n:ℝ)⁻¹ * ∑ i, ∑ j, φ j (w i) ≤ (n:ℝ)⁻¹ * S.card := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_subset (Finset.subset_univ S) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => hout hi j]
    calc ∑ i ∈ S, ∑ j, φ j (w i) ≤ ∑ i ∈ S, (1:ℝ) := Finset.sum_le_sum fun i _ => hle _
      _ = S.card := by simp
  have htot : 1 - 5 * η ≤ (n:ℝ)⁻¹ * S.card := by
    refine le_trans ?_ hcount
    rw [Finset.sum_comm, Finset.mul_sum]
    calc 1 - 5 * η ≤ 1 - κ - N * θ := by linarith
      _ ≤ ∑ j, ∫ x, φ j x ∂(ν : Measure T) - N * θ := by linarith
      _ = ∑ j, (∫ x, φ j x ∂(ν : Measure T) - θ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => (hfit j).le
  have hScard : (1 - 5 * η) * n ≤ S.card := by
    have := mul_le_mul_of_nonneg_right htot hn0.le
    rwa [mul_right_comm, inv_mul_cancel₀ hn0.ne', one_mul] at this
  have hSpos : (0:ℝ) < S.card := lt_of_lt_of_le (mul_pos (by linarith) hn0) hScard
  have hSne : S.Nonempty := Finset.card_pos.mp (by exact_mod_cast hSpos)
  have hSn : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
  refine ⟨S, hSne, ?_, ?_⟩
  · have e : (Sᶜ.card : ℝ) = n - S.card := by
      have := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at this
      have : (S.card : ℝ) + Sᶜ.card = n := by exact_mod_cast this
      linarith
    rw [e]; nlinarith
  have : Nonempty S := hSne.to_subtype
  let ψ (j : J) (x : T) : ℝ≥0∞ := ENNReal.ofReal (φ j x)
  have hψm (j) : Measurable (ψ j) := (φ j).continuous.measurable.ennreal_ofReal
  have hψs (x) : ∑ j, ψ j x ≤ 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => h0 j x]
    exact ENNReal.ofReal_le_one.mpr (hle x)
  have hψne {j x} (h : ψ j x ≠ 0) : φ j x ≠ 0 := fun e => h (by simp [ψ, e])
  have hsample (j) : ∫ x, φ j x ∂(ν : Measure T) - θ ≤ ∫ x, φ j x ∂(emp fun i : S => w i) := by
    refine (hfit j).le.trans ?_
    rw [integral_emp, Fintype.card_coe, Finset.sum_coe_sort S fun i => φ j (w i),
      ← Finset.sum_subset (Finset.subset_univ S) fun i _ hi => hout hi j]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hSpos hSn) (Finset.sum_nonneg fun i _ => h0 j _)
  have hsc := soft_coupling (μ := emp fun i : S => w i) (ν := (ν : Measure T)) hψm hψs
    (ε := ENNReal.ofReal (Real.sqrt ε / 2)) (τ := ENNReal.ofReal (κ + N * θ)) (R := ENNReal.ofReal R') o
    (fun j x y hx hy => by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdiam j x y (hψne hx) (hψne hy)))
    (ae_emp fun i => by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (Finset.mem_filter.mp i.2).2)
    (by
      simp_rw [ψ, lintegral_cell _ _ (h0 _), ← ENNReal.ofReal_min]
      have hp (j) : 0 ≤ min (∫ x, φ j x ∂(emp fun i : S => w i)) (∫ x, φ j x ∂(ν : Measure T)) :=
        le_min (integral_nonneg (h0 j)) (integral_nonneg (h0 j))
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hp j,
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun j _ => hp j) (by positivity)]
      apply ENNReal.one_le_ofReal.mpr
      have : ∑ j, (∫ x, φ j x ∂(ν : Measure T) - θ) ≤
          ∑ j, min (∫ x, φ j x ∂(emp fun i : S => w i)) (∫ x, φ j x ∂(ν : Measure T)) :=
        Finset.sum_le_sum fun j _ => le_min (hsample j) (by linarith)
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      linarith)
  refine hsc.trans ?_
  have hsub : ∫⁻ y in {y | ENNReal.ofReal R' < edist y o}, edist y o ^ 2 ∂(ν : Measure T) ≤
      ENNReal.ofReal η := by
    refine le_trans (lintegral_mono_set fun y hy => ?_) hR
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hy
  have hRt : ENNReal.ofReal R' ^ 2 * ENNReal.ofReal (κ + N * θ) ≤ ENNReal.ofReal (5 * η) := by
    rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  have hδ2 : ENNReal.ofReal (Real.sqrt ε / 2) ^ 2 = ENNReal.ofReal (ε / 4) := by
    rw [← ENNReal.ofReal_pow hδ.le, div_pow, Real.sq_sqrt hε.le]; norm_num
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  calc _ ≤ ENNReal.ofReal (ε / 4) + 2 * ENNReal.ofReal (5 * η) +
        2 * (ENNReal.ofReal η + ENNReal.ofReal (5 * η)) := by
        rw [hδ2]; gcongr
    _ = ENNReal.ofReal (ε / 4 + 2 * (5 * η) + 2 * (η + 5 * η)) := by
        rw [two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by linarith)

end Projection.Law
#print axioms Projection.Law.exists_cells
#print axioms Projection.Law.tail_small
#print axioms Projection.Law.near_fit
