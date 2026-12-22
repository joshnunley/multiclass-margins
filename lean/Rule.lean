import Label
/-! The two threshold formulas satisfy the assumptions of the abstract envelopes. This gives
Section 2.1 of the paper: both thresholds are at least `c(t)`, continuous, strictly increasing,
and run from zero to infinity. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

section Trial
variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C (coin r) μ) (P : Price r) (Δ : Simplex r)

/-- The normalized norms of the displacements that meet the margin, for one schedule and price. -/
def trial (hr : 0 < r) : Trial where
  costs t := {a | ∃ D, Meets Y Δ t D ∧ a = size Y P D / Real.sqrt (budget C P)}
  feasible t := ⟨_, _, meets_move Y Δ t, rfl⟩
  nonneg := by rintro t _ ⟨D, -, rfl⟩; exact div_nonneg (size_nonneg Y P D) (Real.sqrt_nonneg _)
  weaken := by
    rintro x y h _ ⟨D, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨D, ⟨h1, h2, h3.mono fun ω hω => Δ.cone_mono h hω⟩, rfl⟩
  move := by
    rintro x y h _ ⟨D, ⟨h1, h2, h3⟩, rfl⟩
    have hv : Measurable[Y.F 0] fun ω => Δ.v (lab (Y.mark ω)) := (measurable_from_top (f := Δ.v)).comp (lab_meas.comp Y.mark_meas)
    obtain ⟨h4, h5⟩ := known_cost Y P hv fun ω => Δ.vertex_le _
    have hV := Real.sqrt_pos.mpr (budget_pos (C := C) P hr)
    refine ⟨_, ⟨D + (y - x) • fun ω => Δ.v (lab (Y.mark ω)), ⟨?_, h2.add (h4.const_smul _), ?_⟩, rfl⟩, ?_⟩
    · exact h1.add ((hv.mono (Y.F.mono zero_le_one) le_rfl).const_smul (y - x))
    · filter_upwards [h3] with ω hω
      have := Δ.cone_shift (b := y - x) hω
      rw [add_sub_cancel, add_assoc] at this
      exact this
    · rw [div_add' _ _ _ hV.ne', div_le_div_iff_of_pos_right hV]
      refine (size_add Y P h2 (h4.const_smul _)).trans (add_le_add le_rfl ?_)
      rw [size_smul Y P h4, abs_of_nonneg (sub_nonneg.mpr h)]
      exact mul_le_mul_of_nonneg_left h5 (sub_nonneg.mpr h)
  blend := by
    rintro x y q h0 h1 _ ⟨D, ⟨a1, a2, a3⟩, rfl⟩ _ ⟨E, ⟨b1, b2, b3⟩, rfl⟩
    have hV := Real.sqrt_pos.mpr (budget_pos (C := C) P hr)
    refine ⟨_, ⟨(1 - q) • D + q • E, ⟨(a1.const_smul _).add (b1.const_smul _), (a2.const_smul _).add (b2.const_smul _), ?_⟩, rfl⟩, ?_⟩
    · filter_upwards [a3, b3] with ω h2 h3
      have := Δ.cone_blend h0 h1 h2 h3
      convert! this using 1
      simp only [Pi.add_apply, Pi.smul_apply]
      module
    · rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hV]
      refine (size_add Y P (a2.const_smul _) (b2.const_smul _)).trans (le_of_eq ?_)
      rw [size_smul Y P a2, size_smul Y P b2, abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg h0]

variable (hr : 0 < r)

/-- **The bound for negative margins.** -/
theorem trial_stop (hC : C.S 0 = 0) {t : ℝ} (ht : t < 0) : (trial Y P Δ hr).price t ≤ Real.sqrt (2 * r) / |t| := by
  have hV := Real.sqrt_pos.mpr (budget_pos (C := C) P hr)
  have hq : 0 < |t| / Real.sqrt 2 := div_pos (abs_pos.mpr ht.ne) (by positivity)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h1, h2, h3, h4⟩ := halt Y P hC hq (mul_pos hε hV)
  refine ((trial Y P Δ hr).entry (a := size Y P D / Real.sqrt (budget C P)) ⟨D, ⟨h1, h2, Eventually.of_forall fun ω => Δ.ball_mem ?_⟩, rfl⟩).trans ?_
  · rw [← abs_of_neg ht]
    calc Real.sqrt 2 * ‖Y.B 1 ω + D ω‖ ≤ Real.sqrt 2 * (|t| / Real.sqrt 2) := mul_le_mul_of_nonneg_left (h3 ω) (by positivity)
      _ = |t| := by field_simp
  · rw [div_le_iff₀ hV, add_mul]
    refine h4.trans (add_le_add (le_of_eq ?_) le_rfl)
    have e : (r:ℝ) / (|t| / Real.sqrt 2) ^ 2 = 2 * r / |t| ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp
    rw [e, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq (abs_nonneg t)]

include hr in
theorem least_mean (hC : C.S 0 = 0) {t : ℝ} {D : Ω → Ev r} (hD : Meets Y Δ t D) : r * base Δ t ≤ ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
  have h1 := mean_last Y hC (f := fun l z => ‖Δ.push t l z‖ ^ 2) (fun l => (Δ.push_cont.norm.pow 2).measurable) (norm_int_sq Δ t)
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [base_eq, ← mul_assoc, mul_inv_cancel₀ hr', one_mul, ← smul_eq_mul, ← h1.2]
  refine integral_mono_ae h1.1 hD.2.1.integrable_norm_pow' ?_
  filter_upwards [hD.2.2] with ω h
  have := Δ.push_least h (Y.B 1 ω)
  rw [add_sub_cancel_left] at this
  nlinarith [sq_nonneg ‖Y.B 1 ω + D ω - Δ.near t (lab (Y.mark ω)) (Y.B 1 ω)‖]

/-- The constant price charges the mean square. -/
theorem flat_cost (hP : ∀ s, P.K s = 1) (D : Ω → Ev r) (hD : MemLp D 2 μ) : Y.cost P D = ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
  have h (n : ℕ) : Y.grid P D n = ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
    rw [Y.grid_split, trace_second hD]
    simp only [hP, sub_self, Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero, add_zero]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [act, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
  exact tendsto_nhds_unique (Y.grid_tendsto P hD) (by simp_rw [funext h]; exact tendsto_const_nhds)

theorem flat_budget (hP : ∀ s, P.K s = 1) : budget C P = r := by
  have h (n : ℕ) : budGrid C P n = r := by simp [budGrid, hP]
  rw [budget]; simp_rw [h]; exact ciInf_const

theorem trial_floor (hC : C.S 0 = 0) (hP : ∀ s, P.K s = 1) (t : ℝ) : Real.sqrt (base Δ t) ≤ (trial Y P Δ hr).price t := by
  refine (trial Y P Δ hr).lower ?_
  rintro _ ⟨D, hD, rfl⟩
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  rw [flat_budget P hP, le_div_iff₀ (Real.sqrt_pos.mpr hr'), size, flat_cost Y P hP D hD.2.1, ← Real.sqrt_mul' _ hr'.le]
  refine Real.sqrt_le_sqrt ?_
  rw [mul_comm]; exact least_mean Y Δ hr hC hD
end Trial

variable (Δ : Simplex r)

theorem other (hr : 0 < r) (l : Fin (r + 1)) : ∃ j, j ≠ l := by
  have : Nontrivial (Fin (r + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact exists_ne l

/-- One comparison bounds the distance from below. -/
theorem push_ge (t : ℝ) {l j : Fin (r + 1)} (hj : j ≠ l) (z : Ev r) : t - ⟪Δ.dir l j, z⟫ ≤ Real.sqrt 2 * ‖Δ.push t l z‖ := by
  have h1 := Δ.near_mem (t := t) (l := l) z j hj
  have h2 := real_inner_le_norm (Δ.push t l z) (Δ.dir l j)
  rw [Δ.dir_norm hj] at h2
  rw [Simplex.near, inner_add_left] at h1
  rw [real_inner_comm z] ; linarith

theorem push_mean_ge (t : ℝ) {l j : Fin (r + 1)} (hj : j ≠ l) (a : Ev r) :
    t - ⟪Δ.dir l j, a⟫ ≤ Real.sqrt 2 * ∫ z, ‖Δ.push t l (z + a)‖ ∂(stdGaussian (Ev r)) := by
  have hi : Integrable (fun z : Ev r => ‖Δ.push t l (z + a)‖) (stdGaussian (Ev r)) := by
    refine ((id_int.norm.add (integrable_const ‖a‖)).add (integrable_const |t|)).mono (Δ.push_cont.comp (continuous_id.add continuous_const)).norm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [norm_norm]
    refine ((push_size Δ t l _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (le_abs_self _)
  have h2 : Integrable (fun z : Ev r => t - ⟪Δ.dir l j, z + a⟫) (stdGaussian (Ev r)) := by
    simp only [inner_add_right]
    exact (integrable_const t).sub ((id_int.const_inner _).add (integrable_const _))
  have h3 := integral_mono h2 (hi.const_mul (Real.sqrt 2)) fun z => push_ge Δ t hj (z + a)
  rw [integral_const_mul] at h3
  refine le_trans (le_of_eq ?_) h3
  simp only [inner_add_right]
  rw [integral_sub (integrable_const _) ((id_int.const_inner _).add (integrable_const _)), integral_add (id_int.const_inner _) (integrable_const _), inner_mean]
  simp

theorem base_pos (hr : 0 < r) (t : ℝ) : 0 < base Δ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := other hr 0
  have h0 (l) : 0 ≤ ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) := integral_nonneg fun _ => by positivity
  have h : 0 < ∫ z, ‖Δ.push t 0 z‖ ^ 2 ∂(stdGaussian (Ev r)) := by
    refine lt_of_le_of_ne (h0 0) fun he => ?_
    have h1 := (integral_eq_zero_iff_of_nonneg (fun _ => by positivity) (norm_int_sq Δ t 0)).mp he.symm
    let a : Ev r := (-(|t| + 1)) • Δ.dir 0 j
    have h2 := push_mean_ge Δ t hj a
    have h3 := std_shift (φ := fun z => ‖Δ.push t 0 z‖) Δ.push_cont.norm.measurable a
    have h4 : ∫ x, Real.exp (⟪x, a⟫ - ‖a‖ ^ 2 / 2) * ‖Δ.push t 0 x‖ ∂(stdGaussian (Ev r)) = 0 := by
      refine integral_eq_zero_of_ae (h1.mono fun x hx => ?_)
      have : ‖Δ.push t 0 x‖ = 0 := by simpa using hx
      simp [this]
    rw [h3, h4, mul_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, Δ.dir_sq hj] at h2
    linarith [neg_abs_le t, abs_nonneg t]
  rw [base_eq]
  exact mul_pos (inv_pos.mpr hr') (mul_pos (by positivity) (Finset.sum_pos' (fun l _ => h0 l) ⟨0, Finset.mem_univ _, h⟩))

theorem sq_mean_le {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {f : A → ℝ} (h1 : Integrable f ν)
    (h2 : Integrable (fun x => f x ^ 2) ν) : (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  set m := ∫ x, f x ∂ν with hm
  have h3 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (f x - m) ^ 2) = fun x => (f x ^ 2 - 2 * m * f x) + m ^ 2 := by funext x; ring
  have a1 : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, (f x ^ 2 - 2 * m * f x) ∂ν + ∫ _, m ^ 2 ∂ν := by
    rw [e]; exact integral_add (h2.sub (h1.const_mul _)) (integrable_const _)
  rw [a1, integral_sub h2 (h1.const_mul _), integral_const_mul, ← hm] at h3
  simp only [integral_const, probReal_univ, one_smul] at h3
  linarith

theorem push_int (t : ℝ) (l : Fin (r + 1)) : Integrable (fun z => ‖Δ.push t l z‖) (stdGaussian (Ev r)) := by
  refine (id_int.norm.add (integrable_const |t|)).mono Δ.push_cont.norm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_norm]; exact (push_size Δ t l _).trans (le_abs_self _)

theorem base_ge (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / (2 * r) ≤ base Δ t := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h (l : Fin (r + 1)) : t ^ 2 / 2 ≤ ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) := by
    obtain ⟨j, hj⟩ := other hr l
    have h1 := push_mean_ge Δ t hj 0
    simp only [add_zero, inner_zero_right, sub_zero] at h1
    have h2 : (∫ z, ‖Δ.push t l z‖ ∂(stdGaussian (Ev r))) ^ 2 ≤ ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) :=
      sq_mean_le (push_int Δ t l) (norm_int_sq Δ t l)
    have h3 := pow_le_pow_left₀ ht h1 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h3
    linarith
  rw [base_eq]
  have h1 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => h l
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  calc t ^ 2 / (2 * r) = (r:ℝ)⁻¹ * (((r:ℝ) + 1)⁻¹ * ((r + 1) * (t ^ 2 / 2))) := by field_simp
    _ ≤ _ := by gcongr

/-- A schedule that starts at zero. -/
def Plan (r : ℕ) : Type := {C : Clock r // C.S 0 = 0}

/-- The schedule with one segment. -/
def unitSched (r : ℕ) : Sched r where
  m := 1
  a _ := 1
  lam _ := 0
  final := 1
  psd _ := PosSemidef.one
  sum := by simp
  nonneg _ := le_rfl
  mono := monotone_const
  pos := PosDef.one

instance : Nonempty (Sched r) := ⟨unitSched r⟩

theorem clock_zero (S : Sched r) : S.clock.S 0 = 0 := by
  show S.cov (S.m * 0) = 0
  rw [mul_zero, S.cov_zero]

instance : Nonempty (Plan r) := ⟨⟨(unitSched r).clock, clock_zero _⟩⟩

/-- The constant price. -/
def flat (r : ℕ) : Price r where
  K _ := 1
  pos := PosDef.one
  mono _ _ _ _ _ := by rw [sub_self]; exact PosSemidef.zero
  cont := continuousOn_const

instance : Nonempty (Price r) := ⟨flat r⟩

/-- One Gaussian process for every schedule. -/
structure Paths (r : ℕ) where
  Ω : Plan r → Type
  mΩ : ∀ C, MeasurableSpace (Ω C)
  μ : ∀ C, Measure (Ω C)
  prob : ∀ C, IsProbabilityMeasure (μ C)
  flow : ∀ C : Plan r, Flow C.1 (coin r) (μ C)
attribute [instance] Paths.mΩ Paths.prob

theorem paths_exist (r : ℕ) : Nonempty (Paths r) := by
  choose Ω m μ hμ Y using fun C : Plan r => flow_exists C.1 C.2 (coin r)
  exact ⟨⟨Ω, m, μ, hμ, fun C => (Y C).some⟩⟩

theorem stop_all {hr : 0 < r} {t ε : ℝ} (hε : 0 < ε) : ∃ z < t, z < 0 ∧ Real.sqrt (2 * r) / |z| ≤ ε := by
  have h1 : 0 < Real.sqrt (2 * r) := Real.sqrt_pos.mpr (mul_pos two_pos (by exact_mod_cast hr))
  have h2 : 0 < Real.sqrt (2 * r) / ε := by positivity
  refine ⟨min (t - 1) (-(Real.sqrt (2 * r) / ε)), (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith), ?_⟩
  have h3 : Real.sqrt (2 * r) / ε ≤ |min (t - 1) (-(Real.sqrt (2 * r) / ε))| := by
    rw [abs_of_neg ((min_le_right _ _).trans_lt (by linarith))]
    linarith [min_le_right (t - 1) (-(Real.sqrt (2 * r) / ε))]
  rw [div_le_iff₀ (h2.trans_le h3)]
  rw [div_le_iff₀ hε] at h3
  linarith

theorem base_large (hr : 0 < r) (b : ℝ) : ∃ t, b < Real.sqrt (base Δ t) := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine ⟨Real.sqrt (2 * r) * (|b| + 1), ?_⟩
  have h := base_ge Δ hr (t := Real.sqrt (2 * r) * (|b| + 1)) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by positivity)] at h
  have h2 := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (by positivity)] at h2
  linarith [le_abs_self b]

/-- **The restricted formula**: the schedule is chosen before the price. -/
def resGame (hr : 0 < r) (Z : Paths r) : Game (Plan r) (Price r) where
  test C P := trial (Z.flow C) P Δ hr
  floor t := Real.sqrt (base Δ t)
  positive t := Real.sqrt_pos.mpr (base_pos Δ hr t)
  identity C t := ⟨flat r, trial_floor (Z.flow C) (flat r) Δ hr C.2 (fun _ => rfl) t⟩
  large := base_large Δ hr
  stop t ε hε := by
    obtain ⟨z, h1, h2, h3⟩ := stop_all (hr := hr) (t := t) hε
    exact ⟨z, h1, fun C P => (trial_stop (Z.flow C) P Δ hr C.2 h2).trans h3⟩

/-- **The unrestricted formula**: the largest value over compatible pairs. -/
def allGame (hr : 0 < r) (Z : Systems r (coin r)) : Game Unit (Sched r) where
  test _ S := trial (Z.sys S).flow S.rated Δ hr
  floor t := Real.sqrt (base Δ t)
  positive t := Real.sqrt_pos.mpr (base_pos Δ hr t)
  identity _ t := ⟨unitSched r, trial_floor (Z.sys _).flow (unitSched r).rated Δ hr (clock_zero _) (fun s => by
    show ((unitSched r).final + _)⁻¹ = 1
    simp [unitSched]) t⟩
  large := base_large Δ hr
  stop t ε hε := by
    obtain ⟨z, h1, h2, h3⟩ := stop_all (hr := hr) (t := t) hε
    exact ⟨z, h1, fun _ S => (trial_stop (Z.sys S).flow S.rated Δ hr (clock_zero S) h2).trans h3⟩

/-- `δ_res`. -/
def deltaRes (hr : 0 < r) (Z : Paths r) (t : ℝ) : ℝ := (resGame Δ hr Z).threshold t
/-- `δ_all`. -/
def deltaAll (hr : 0 < r) (Z : Systems r (coin r)) (t : ℝ) : ℝ := (allGame Δ hr Z).threshold t

variable (hr : 0 < r) (Z : Paths r) (W : Systems r (coin r))

/-- The infimum of the costs in the threshold formulas. -/
def testCost {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Flow C (coin r) μ) (P : Price r) (t : ℝ) : ℝ := (⨅ D : {D // Meets Y Δ t D}, Y.cost P D.1) / budget C P

theorem testCost_eq {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (Y : Flow C (coin r) μ) (P : Price r) (t : ℝ) :
    sInf ((fun x : ℝ => x ^ 2) '' (trial Y P Δ hr).costs t) = testCost Δ Y P t := by
  have hV := budget_pos (C := C) P hr
  have : Nonempty {D // Meets Y Δ t D} := ⟨⟨_, meets_move Y Δ t⟩⟩
  rw [testCost, div_eq_inv_mul, Real.mul_iInf_of_nonneg (inv_nonneg.mpr hV.le), iInf]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨D, hD, rfl⟩, rfl⟩
    refine ⟨⟨D, hD⟩, ?_⟩
    simp only [div_pow, size_sq Y P hD.2.1, Real.sq_sqrt hV.le, inv_mul_eq_div]
  · rintro ⟨⟨D, hD⟩, rfl⟩
    refine ⟨_, ⟨D, hD, rfl⟩, ?_⟩
    simp only [div_pow, size_sq Y P hD.2.1, Real.sq_sqrt hV.le, inv_mul_eq_div]

/-- **Equation (5)**, the restricted threshold. -/
theorem deltaRes_eq (t : ℝ) : deltaRes Δ hr Z t = ⨅ C : Plan r, ⨆ P : Price r, testCost Δ (Z.flow C) P t := by
  rw [deltaRes, Game.value]
  exact iInf_congr fun C => iSup_congr fun P => testCost_eq Δ hr (Z.flow C) P t

/-- **Equation (5)**, the unrestricted threshold. -/
theorem deltaAll_eq (t : ℝ) : deltaAll Δ hr W t = ⨆ S : Sched r, testCost Δ (W.sys S).flow S.rated t := by
  refine (Game.value _ t).trans (ciInf_unique.trans ?_)
  exact iSup_congr fun S => testCost_eq Δ hr (W.sys S).flow S.rated t

theorem base_le_res (t : ℝ) : base Δ t ≤ deltaRes Δ hr Z t := by
  have h := (resGame Δ hr Z).lower t
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  exact (Real.sq_sqrt (base_pos Δ hr t).le).symm.trans_le h1

theorem base_le_all (t : ℝ) : base Δ t ≤ deltaAll Δ hr W t := by
  have h := (allGame Δ hr W).lower t
  have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  exact (Real.sq_sqrt (base_pos Δ hr t).le).symm.trans_le h1

/-- **The restricted threshold is continuous and strictly increasing and takes every positive value once.** -/
theorem deltaRes_curve : Continuous (deltaRes Δ hr Z) ∧ StrictMono (deltaRes Δ hr Z) ∧ (∀ t, 0 < deltaRes Δ hr Z t) ∧
    ∀ δ : ℝ, 0 < δ → ∃! t, deltaRes Δ hr Z t = δ :=
  ⟨(resGame Δ hr Z).root_lipschitz.continuous.pow 2, (resGame Δ hr Z).strict, fun t => pow_pos ((resGame Δ hr Z).pos t) 2,
    fun _ h => (resGame Δ hr Z).inverse h⟩

/-- **The unrestricted threshold is continuous and strictly increasing and takes every positive value once.** -/
theorem deltaAll_curve : Continuous (deltaAll Δ hr W) ∧ StrictMono (deltaAll Δ hr W) ∧ (∀ t, 0 < deltaAll Δ hr W t) ∧
    ∀ δ : ℝ, 0 < δ → ∃! t, deltaAll Δ hr W t = δ :=
  ⟨(allGame Δ hr W).root_lipschitz.continuous.pow 2, (allGame Δ hr W).strict, fun t => pow_pos ((allGame Δ hr W).pos t) 2,
    fun _ h => (allGame Δ hr W).inverse h⟩
end Multi
#print axioms Multi.deltaRes_eq
#print axioms Multi.deltaAll_eq
#print axioms Multi.deltaRes_curve
#print axioms Multi.deltaAll_curve
#print axioms Multi.paths_exist
#print axioms Multi.trial_stop
#print axioms Multi.trial_floor
#print axioms Multi.base_ge
#print axioms Multi.base_pos
