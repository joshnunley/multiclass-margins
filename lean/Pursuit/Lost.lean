import Pursuit.FlowPlan
/-! The least cost under weak limits of laws and limits of schedules, with the second moments that escape. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- The controls pay for the vector that they build, at the first price. -/
theorem form_le_size {K : Mt r} (hK : K.PosDef) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian) {N : ℕ}
    (hT : tail (fun i => q i * q i) N 0 = K⁻¹) (w : ℕ → Ev r) :
    ⟪∑ i ∈ Finset.range (N + 1), act (q i) (w i), act K (∑ i ∈ Finset.range (N + 1), act (q i) (w i))⟫ ≤ ∑ i ∈ Finset.range (N + 1), ‖w i‖ ^ 2 := by
  set y := ∑ i ∈ Finset.range (N + 1), act (q i) (w i) with hy
  set p := act K y with hp
  have h1 : ⟪y, p⟫ = ∑ i ∈ Finset.range (N + 1), ⟪w i, act (q i) p⟫ := by
    conv_lhs => rw [hy, sum_inner]
    exact Finset.sum_congr rfl fun i _ => act_symm (hq i) _ _
  have h2 : ∑ i ∈ Finset.range (N + 1), ‖act (q i) p‖ ^ 2 = ⟪y, p⟫ := by
    have a1 (i : ℕ) : ‖act (q i) p‖ ^ 2 = ⟪p, act (q i * q i) p⟫ := by
      rw [← real_inner_self_eq_norm_sq, act_symm (hq i), ← act_mul]
    simp_rw [a1]
    rw [← inner_sum]
    have a2 : ∑ i ∈ Finset.range (N + 1), act (q i * q i) p = act (tail (fun i => q i * q i) N 0) p := by
      rw [tail, ← Finset.range_eq_Ico, act, map_sum, _root_.sum_apply]
    rw [a2, hT, hp, ← act_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hK.isUnit)]
    have a3 : act (1 : Mt r) y = y := by rw [act, map_one]; rfl
    rw [a3, real_inner_comm]
  have h3 : ⟪y, p⟫ ≤ ∑ i ∈ Finset.range (N + 1), (‖w i‖ ^ 2 / 2 + ‖act (q i) p‖ ^ 2 / 2) := by
    conv_lhs => rw [h1]
    refine Finset.sum_le_sum fun i _ => ?_
    have := real_inner_le_norm (w i) (act (q i) p)
    nlinarith [sq_nonneg (‖w i‖ - ‖act (q i) p‖)]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h2] at h3
  linarith

/-- Splitting a quadratic form of a sum. -/
theorem form_split {M : Mt r} (hM : M.PosSemidef) {s : ℝ} (hs : s < 1) (a b : Ev r) :
    s * ⟪a + b, act M (a + b)⟫ ≤ ⟪b, act M b⟫ + s / (1 - s) * ⟪a, act M a⟫ := by
  have h1 : 0 < 1 - s := by linarith
  have h2 := act_nonneg hM ((1 - s) • b - s • a)
  have h3 : ⟪b, act M a⟫ = ⟪a, act M b⟫ := by rw [real_inner_comm, act_symm hM.1]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, h3] at h2
  simp only [map_add, inner_add_left, inner_add_right, h3]
  rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ h1]
  nlinarith

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}

/-- The second moment of the scores of a law, at the price `K`. -/
def moment (K : Mt r) (ν : Measure (Joint Θ r)) : ℝ := (K * second ν fun z => z.snd).trace

theorem snd_cont : Continuous fun z : Joint Θ r => z.snd := (WithLp.prod_continuous_ofLp 2 Θ (Ev r)).snd

theorem moment_eq {K : Mt r} {ν : Measure (Joint Θ r)} [IsProbabilityMeasure ν] (h : MemLp (fun z : Joint Θ r => z.snd) 2 ν) :
    moment K ν = ∫ z, ⟪z.snd, act K z.snd⟫ ∂ν := trace_second h K

/-- The slack of a record. -/
def spare (K : Mt r) (q : ℕ → Mt r) (s : ℝ) (z : Rec Θ r N) : ℝ :=
  size z - s * ⟪(fin q z).snd, act K (fin q z).snd⟫ + s / (1 - s) * ⟪total z, act K (total z)⟫

theorem spare_nonneg {K : Mt r} (hK : K.PosDef) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hT : tail (fun i => q i * q i) N 0 = K⁻¹) {s : ℝ} (hs : s < 1) (z : Rec Θ r N) : 0 ≤ spare K q s z := by
  have h1 := form_le_size hK hq hT fun i => ct i z
  have h2 := form_split hK.posSemidef hs (total z) (∑ i ∈ Finset.range (N + 1), act (q i) (ct i z))
  have h3 : (fin q z).snd = total z + ∑ i ∈ Finset.range (N + 1), act (q i) (ct i z) := rfl
  rw [spare, h3]
  have h4 : size z = ∑ i ∈ Finset.range (N + 1), ‖ct i z‖ ^ 2 := rfl
  linarith

theorem spare_cont (K : Mt r) (q : ℕ → Mt r) (s : ℝ) : Continuous (spare K q s : Rec Θ r N → ℝ) := by
  have h1 : Continuous fun z : Rec Θ r N => (fin q z).snd := snd_cont.comp (fin_cont q)
  exact (size_cont.sub (continuous_const.mul (h1.inner ((act K).continuous.comp h1)))).add
    (continuous_const.mul (total_cont.inner ((act K).continuous.comp total_cont)))

/-- The second moment of the Gaussian at the price `K`. -/
def base (K : Mt r) : ℝ := ∫ x, ⟪x, act K x⟫ ∂(gau (1 : Mt r))

/-- The mean slack of a plan. -/
theorem spare_mean (K : Mt r) (q : ℕ → Mt r) (s : ℝ) {π : Measure (Rec Θ r N)} [IsProbabilityMeasure π] {ν : Measure (Joint Θ r)}
    (hν : π.map (fin q) = ν) (h2 : MemLp (fun z : Joint Θ r => z.snd) 2 ν) (hg : π.map total = gau 1) (he : energy π ≠ ⊤) :
    Integrable (spare K q s) π ∧ ∫ z, spare K q s z ∂π = (energy π).toReal - s * moment K ν + s / (1 - s) * base K := by
  have hf := (fin_cont (Θ := Θ) (N := N) q).measurable
  have ht := (total_cont (Θ := Θ) (r := r) (N := N)).measurable
  have : IsProbabilityMeasure ν := by rw [← hν]; exact Measure.isProbabilityMeasure_map hf.aemeasurable
  have i1 : Integrable (size : Rec Θ r N → ℝ) π :=
    (lintegral_ofReal_ne_top_iff_integrable size_cont.aestronglyMeasurable (Eventually.of_forall size_nonneg)).mp he
  have c2 : Continuous fun z : Joint Θ r => ⟪z.snd, act K z.snd⟫ := snd_cont.inner ((act K).continuous.comp snd_cont)
  have c3 : Continuous fun x : Ev r => ⟪x, act K x⟫ := continuous_id.inner (act K).continuous
  have j2 : Integrable (fun z : Joint Θ r => ⟪z.snd, act K z.snd⟫) (π.map (fin q)) := by rw [hν]; exact ip_int h2 (MemLp.act' h2 K)
  have hG : MemLp (id : Ev r → Ev r) 2 (gau (1 : Mt r)) := IsGaussian.memLp_two_id
  have j3 : Integrable (fun x : Ev r => ⟪x, act K x⟫) (π.map total) := by rw [hg]; exact ip_int hG (MemLp.act' hG K)
  have i2 := (integrable_map_measure c2.aestronglyMeasurable hf.aemeasurable).mp j2
  have i3 := (integrable_map_measure c3.aestronglyMeasurable ht.aemeasurable).mp j3
  have e1 : ∫ z, size z ∂π = (energy π).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall size_nonneg) size_cont.aestronglyMeasurable
  have e2 : ∫ z, ⟪(fin q z).snd, act K (fin q z).snd⟫ ∂π = moment K ν := by
    rw [moment_eq h2, ← hν]; exact (integral_map hf.aemeasurable c2.aestronglyMeasurable).symm
  have e3 : ∫ z, ⟪total z, act K (total z)⟫ ∂π = base K := by
    rw [base, ← hg]; exact (integral_map ht.aemeasurable c3.aestronglyMeasurable).symm
  let f2 (z : Rec Θ r N) : ℝ := ⟪(fin q z).snd, act K (fin q z).snd⟫
  let f3 (z : Rec Θ r N) : ℝ := ⟪total z, act K (total z)⟫
  have i2' : Integrable f2 π := i2
  have i3' : Integrable f3 π := i3
  have i4 : Integrable (fun z => size z - s * f2 z) π := i1.sub (i2'.const_mul s)
  refine ⟨i4.add (i3'.const_mul (s / (1 - s))), ?_⟩
  have a1 : ∫ z, (size z - s * f2 z + s / (1 - s) * f3 z) ∂π = ∫ z, (size z - s * f2 z) ∂π + ∫ z, s / (1 - s) * f3 z ∂π :=
    integral_add i4 (i3'.const_mul (s / (1 - s)))
  have a2 : ∫ z, (size z - s * f2 z) ∂π = ∫ z, size z ∂π - ∫ z, s * f2 z ∂π := integral_sub i1 (i2'.const_mul s)
  rw [integral_const_mul] at a1 a2
  rw [a2, e1, show ∫ z, f2 z ∂π = moment K ν from e2, show ∫ z, f3 z ∂π = base K from e3] at a1
  exact a1

variable {ρ : Measure Θ}

/-- **Limits of fitted vectors on a grid.** -/
theorem limit_grid {Ω' : ℕ → Type*} [∀ j, MeasurableSpace (Ω' j)] {μ' : ∀ j, Measure (Ω' j)} [∀ j, IsProbabilityMeasure (μ' j)]
    {C' : ℕ → Clock r} (Y' : ∀ j, Flow (C' j) ρ (μ' j))
    {C : Clock r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C ρ μ) (P : Price r)
    (hC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun j => (C' j).S t) atTop (𝓝 (C.S t)))
    {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)} (hν : Tendsto ν' atTop (𝓝 ν))
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 ≤ c) {D' : ∀ j, Ω' j → Ev r} (hD : ∀ j, (Y' j).Fits u (ν' j) (D' j))
    (hg : ∀ j, (Y' j).grid P (D' j) n ≤ c) {s a : ℝ} (hs1 : s < 1)
    (ha : Tendsto (fun j => s * moment (P.K 0) (ν' j : Measure (Joint Θ r))) atTop (𝓝 (s * a))) :
    ∃ D : Ω → Ev r, Y.Fits u ν D ∧ u ^ 2 * Y.cost P D + s * (a - moment (P.K 0) (ν : Measure (Joint Θ r))) ≤ u ^ 2 * c := by
  have hρ : IsProbabilityMeasure ρ := by
    rw [← Y.mark_law]; exact Measure.isProbabilityMeasure_map (Y.mark_meas.mono (Y.F.le _) le_rfl).aemeasurable
  obtain ⟨q, hq, hqq⟩ := P.roots hn
  have hT : tail (fun i => q i * q i) (n + 1) 0 = (P.K 0)⁻¹ := by rw [hqq]; exact P.tail_zero hn
  choose π hπ hπν hπg hπe using fun j => (Y' j).record hn hq hqq (hD j)
  let p (j : ℕ) : ProbabilityMeasure (Rec Θ r (n + 1)) := ⟨π j, (hπ j).prob⟩
  have hstep : ∀ k < n + 1, Tendsto (fun j => gauP ((C' j).step n k)) atTop (𝓝 (gauP (C.step n k))) := by
    intro k hk
    refine gau_tendsto (fun j => (C' j).step_psd hn hk) (C.step_psd hn hk) ?_
    cases k with
    | zero => exact hC 0 le_rfl zero_le_one
    | succ k =>
      have d1 := frac_mem hn (show k + 1 ≤ n by omega)
      have d0 := frac_mem hn (show k ≤ n by omega)
      exact (hC _ d1.1 d1.2).sub (hC _ d0.1 d0.2)
  have hpe (j) : energy (p j : Measure (Rec Θ r (n + 1))) ≤ ENNReal.ofReal (u ^ 2 * c) := by
    show energy (π j) ≤ _
    rw [hπe]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg j) (sq_nonneg u))
  obtain ⟨R, φ, hφ, hlim, hR, hRe⟩ := plans_limits hstep ENNReal.ofReal_ne_top p hπ hpe
  have hRt : energy (R : Measure (Rec Θ r (n + 1))) ≠ ⊤ := (hRe.trans_lt ENNReal.ofReal_lt_top).ne
  have hlaw : (R : Measure (Rec Θ r (n + 1))).map (fin q) = ν := by
    have a1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (fin_cont (Θ := Θ) (N := n + 1) q)
    have a2 : (fun j => ((p ∘ φ) j).map (fin_cont (Θ := Θ) (N := n + 1) q).measurable.aemeasurable) = ν' ∘ φ := by
      funext j; exact Subtype.ext (hπν (φ j))
    rw [a2] at a1
    exact congrArg (fun Q : ProbabilityMeasure (Joint Θ r) => (Q : Measure (Joint Θ r))) (tendsto_nhds_unique a1 (hν.comp hφ.tendsto_atTop))
  have hgl : (R : Measure (Rec Θ r (n + 1))).map total = gau 1 := by
    have a1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (total_cont (Θ := Θ) (r := r) (N := n + 1))
    have a2 : (fun j => ((p ∘ φ) j).map (total_cont (Θ := Θ) (r := r) (N := n + 1)).measurable.aemeasurable) = fun _ => gauP 1 := by
      funext j; exact Subtype.ext (hπg (φ j))
    rw [a2] at a1
    exact congrArg (fun Q : ProbabilityMeasure (Ev r) => (Q : Measure (Ev r))) (tendsto_nhds_unique a1 tendsto_const_nhds)
  obtain ⟨D, hDf, hDc⟩ := Y.realize hu hn hq hqq hR hRt
  rw [hlaw] at hDf
  refine ⟨D, hDf, ?_⟩
  have hDc' : u ^ 2 * Y.cost P D ≤ (energy (R : Measure (Rec Θ r (n + 1)))).toReal := (ENNReal.ofReal_le_iff_le_toReal hRt).mp hDc
  -- the slack passes to the limit
  have m0 := spare_mean (P.K 0) q s hlaw hDf.memLp hgl hRt
  have mj (j) := spare_mean (π := (p j : Measure (Rec Θ r (n + 1)))) (P.K 0) q s (hπν j) (hD j).memLp (hπg j) ((hpe j).trans_lt ENNReal.ofReal_lt_top).ne
  have hpos (z : Rec Θ r (n + 1)) := spare_nonneg (N := n + 1) P.pos hq hT hs1 z
  set L : ℕ → ℝ := fun j => u ^ 2 * c - s * moment (P.K 0) (ν' j : Measure (Joint Θ r)) + s / (1 - s) * base (P.K 0) with hL
  have hLj (j) : ∫ z, spare (P.K 0) q s z ∂(p j : Measure (Rec Θ r (n + 1))) ≤ L j := by
    rw [(mj j).2, hL]
    have : (energy (p j : Measure (Rec Θ r (n + 1)))).toReal ≤ u ^ 2 * c := ENNReal.toReal_le_of_le_ofReal (by positivity) (hpe j)
    simp only; linarith
  have hLl : Tendsto (L ∘ φ) atTop (𝓝 (u ^ 2 * c - s * a + s / (1 - s) * base (P.K 0))) :=
    ((tendsto_const_nhds.sub ha).add tendsto_const_nhds).comp hφ.tendsto_atTop
  have hL0 : 0 ≤ u ^ 2 * c - s * a + s / (1 - s) * base (P.K 0) :=
    ge_of_tendsto' hLl fun j => (integral_nonneg hpos).trans (hLj (φ j))
  have hlsc := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μs := fun j => ((p ∘ φ) j : Measure (Rec Θ r (n + 1))))
    (spare_cont (P.K 0) q s) hpos fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG
  have hub : liminf (fun j => ∫⁻ z, ENNReal.ofReal (spare (P.K 0) q s z) ∂((p ∘ φ) j : Measure (Rec Θ r (n + 1)))) atTop ≤
      ENNReal.ofReal (u ^ 2 * c - s * a + s / (1 - s) * base (P.K 0)) := by
    rw [← ((ENNReal.continuous_ofReal.tendsto _).comp hLl).liminf_eq]
    refine liminf_le_liminf (Eventually.of_forall fun j => ?_)
    show ∫⁻ z, ENNReal.ofReal (spare (P.K 0) q s z) ∂(p (φ j) : Measure (Rec Θ r (n + 1))) ≤ ENNReal.ofReal (L (φ j))
    rw [← ofReal_integral_eq_lintegral_ofReal (mj (φ j)).1 (Eventually.of_forall hpos)]
    exact ENNReal.ofReal_le_ofReal (hLj (φ j))
  have hfin := hlsc.trans hub
  rw [← ofReal_integral_eq_lintegral_ofReal m0.1 (Eventually.of_forall hpos), ENNReal.ofReal_le_ofReal_iff hL0, m0.2] at hfin
  linarith

/-- Second moments can only drop in a weak limit. -/
theorem moment_drop {K : Mt r} (hK : K.PosSemidef) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Tendsto ν' atTop (𝓝 ν)) (h' : ∀ j, MemLp (fun z : Joint Θ r => z.snd) 2 (ν' j : Measure (Joint Θ r)))
    (h : MemLp (fun z : Joint Θ r => z.snd) 2 (ν : Measure (Joint Θ r))) {a : ℝ}
    (ha : Tendsto (fun j => moment K (ν' j : Measure (Joint Θ r))) atTop (𝓝 a)) : moment K (ν : Measure (Joint Θ r)) ≤ a := by
  have c2 : Continuous fun z : Joint Θ r => ⟪z.snd, act K z.snd⟫ := snd_cont.inner ((act K).continuous.comp snd_cont)
  have hpos (z : Joint Θ r) : 0 ≤ ⟪z.snd, act K z.snd⟫ := act_nonneg hK _
  have e {κ : ProbabilityMeasure (Joint Θ r)} (hκ : MemLp (fun z : Joint Θ r => z.snd) 2 (κ : Measure (Joint Θ r))) :
      ∫⁻ z, ENNReal.ofReal ⟪z.snd, act K z.snd⟫ ∂(κ : Measure (Joint Θ r)) = ENNReal.ofReal (moment K (κ : Measure (Joint Θ r))) := by
    rw [moment_eq hκ, ofReal_integral_eq_lintegral_ofReal (ip_int hκ (MemLp.act' hκ K)) (Eventually.of_forall hpos)]
  have h1 := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μs := fun j => (ν' j : Measure (Joint Θ r)))
    c2 hpos fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν hG
  rw [e h] at h1
  simp_rw [e (h' _)] at h1
  have h2 := ((ENNReal.continuous_ofReal.tendsto _).comp ha).liminf_eq
  rw [show liminf (fun j => ENNReal.ofReal (moment K (ν' j : Measure (Joint Θ r)))) atTop = _ from h2] at h1
  refine (ENNReal.ofReal_le_ofReal_iff (ge_of_tendsto' ha fun j => ?_)).mp h1
  rw [moment_eq (h' j)]; exact integral_nonneg hpos

section Main
variable {Ω' : ℕ → Type*} [∀ j, MeasurableSpace (Ω' j)] {μ' : ∀ j, Measure (Ω' j)} [∀ j, IsProbabilityMeasure (μ' j)]
  {C' : ℕ → Clock r} (Y' : ∀ j, Flow (C' j) ρ (μ' j))
  {C : Clock r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C ρ μ) (P : Price r)

theorem limit_fit (hC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun j => (C' j).S t) atTop (𝓝 (C.S t)))
    {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)} (hν : Tendsto ν' atTop (𝓝 ν))
    {b : ℝ} (hb : 0 ≤ b) (hl : ∀ j, (Y' j).least P u (ν' j : Measure (Joint Θ r)) < ENNReal.ofReal b) {η : ℝ} (hη : 0 < η)
    {s a : ℝ} (hs1 : s < 1)
    (ha : Tendsto (fun j => s * moment (P.K 0) (ν' j : Measure (Joint Θ r))) atTop (𝓝 (s * a))) :
    (∀ j, MemLp (fun z : Joint Θ r => z.snd) 2 (ν' j : Measure (Joint Θ r))) ∧
    ∃ D : Ω → Ev r, Y.Fits u ν D ∧ u ^ 2 * Y.cost P D + s * (a - moment (P.K 0) (ν : Measure (Joint Θ r))) ≤ u ^ 2 * (b + η) := by
  have h1 (j) : ∃ D, (Y' j).Fits u (ν' j) D ∧ (Y' j).cost P D < b := by
    have h2 := hl j
    rw [Flow.least, iInf_lt_iff] at h2
    obtain ⟨D, h2⟩ := h2
    rw [iInf_lt_iff] at h2
    obtain ⟨hD, h2⟩ := h2
    exact ⟨D, hD, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ((Y' j).cost_nonneg P hD.2.1)).mp h2⟩
  choose D' hD hDc using h1
  obtain ⟨κ, hκ, hsize⟩ := Flow.size_le_cost (ρ := ρ) P
  obtain ⟨n, hn, hsmall⟩ := P.small (ε := η / (κ * b + 1)) (by positivity)
  refine ⟨fun j => (hD j).memLp, ?_⟩
  refine limit_grid Y' Y P hC hu hν hn (by positivity) hD (fun j => ?_) hs1 ha
  have h3 := (Y' j).grid_near P (hD j).2.1 hn (by positivity) (hsmall n le_rfl)
  have h4 : ((1 : Mt r) * second (μ' j) (D' j)).trace ≤ κ * b := (hsize (Y' j) _ (hD j).2.1).trans (mul_le_mul_of_nonneg_left (hDc j).le hκ)
  have h5 : η / (κ * b + 1) * ((1 : Mt r) * second (μ' j) (D' j)).trace ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  have := (hDc j).le
  linarith

variable (hC : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Tendsto (fun j => (C' j).S t) atTop (𝓝 (C.S t)))
  {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)} (hν : Tendsto ν' atTop (𝓝 ν))
include hC hu hν

/-- **Equation (20).** Along converging schedules, a weak limit of laws whose second moments
converge to those of the limit plus `E` has a smaller least cost, by at least `u⁻² K₀ : E`. -/
theorem least_lost {E : Mt r} (hE : Tendsto (fun j => second (ν' j : Measure (Joint Θ r)) fun z => z.snd) atTop
      (𝓝 (second (ν : Measure (Joint Θ r)) (fun z => z.snd) + E))) :
    Y.least P u (ν : Measure (Joint Θ r)) + ENNReal.ofReal ((u ^ 2)⁻¹ * (P.K 0 * E).trace) ≤
      liminf (fun j => (Y' j).least P u (ν' j : Measure (Joint Θ r))) atTop := by
  have hu2 : 0 < u ^ 2 := by positivity
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  by_cases hbt : b = ⊤
  · rw [hbt]; exact le_top
  obtain ⟨φ, hφ, hl⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hb)
  have hbr : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hbt
  set M := moment (P.K 0) (ν : Measure (Joint Θ r)) with hM
  have hmom : Tendsto (fun j => moment (P.K 0) ((ν' ∘ φ) j : Measure (Joint Θ r))) atTop (𝓝 (M + (P.K 0 * E).trace)) := by
    have hc : Continuous fun A : Mt r => (P.K 0 * A).trace := (continuous_const.matrix_mul continuous_id).matrix_trace
    have h1 := ((hc.tendsto _).comp hE).comp hφ.tendsto_atTop
    rw [Matrix.mul_add, Matrix.trace_add] at h1
    exact h1
  have key (η : ℝ) (hη : 0 < η) (hη1 : η < 1) := limit_fit (fun j => Y' (φ j)) Y P (fun t h0 h1 => (hC t h0 h1).comp hφ.tendsto_atTop) hu
    (hν.comp hφ.tendsto_atTop) (b := b.toReal) ENNReal.toReal_nonneg (fun j => by rw [hbr]; exact hl j) hη
    (s := 1 - η) (by linarith) (hmom.const_mul (1 - η))
  have he : 0 ≤ (P.K 0 * E).trace := by
    obtain ⟨h1, D, hD, -⟩ := key (1 / 2) (by norm_num) (by norm_num)
    have := moment_drop P.pos.posSemidef (hν.comp hφ.tendsto_atTop) h1 hD.memLp hmom
    linarith
  set e := (P.K 0 * E).trace with hee
  have h1 : ∀ᶠ η : ℝ in 𝓝[>] 0, Y.least P u (ν : Measure (Joint Θ r)) + ENNReal.ofReal ((u ^ 2)⁻¹ * ((1 - η) * e)) ≤ ENNReal.ofReal (b.toReal + η) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with η hη
    obtain ⟨-, D, hD, hDc⟩ := key η hη.1 hη.2
    have h2 : 0 ≤ (u ^ 2)⁻¹ * ((1 - η) * e) := by have := hη.2; have : 0 ≤ 1 - η := by linarith
                                                  positivity
    refine (add_le_add (iInf₂_le D hD) le_rfl).trans ?_
    rw [← ENNReal.ofReal_add (Y.cost_nonneg P hD.2.1) h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (u ^ 2)⁻¹ * (u ^ 2 * Y.cost P D + (1 - η) * (M + e - M)) ≤ (u ^ 2)⁻¹ * (u ^ 2 * (b.toReal + η)) :=
      mul_le_mul_of_nonneg_left hDc (by positivity)
    rw [mul_add, ← mul_assoc, ← mul_assoc _ _ (b.toReal + η), inv_mul_cancel₀ hu2.ne', one_mul, one_mul, add_sub_cancel_left] at h3
    exact h3
  have t1 : Tendsto (fun η : ℝ => Y.least P u (ν : Measure (Joint Θ r)) + ENNReal.ofReal ((u ^ 2)⁻¹ * ((1 - η) * e))) (𝓝[>] 0)
      (𝓝 (Y.least P u (ν : Measure (Joint Θ r)) + ENNReal.ofReal ((u ^ 2)⁻¹ * e))) := by
    have hc : Continuous fun η : ℝ => (u ^ 2)⁻¹ * ((1 - η) * e) := by fun_prop
    have h2 := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp, sub_zero, one_mul] at h2
    exact tendsto_const_nhds.add (h2.mono_left nhdsWithin_le_nhds)
  have t2 : Tendsto (fun η : ℝ => ENNReal.ofReal (b.toReal + η)) (𝓝[>] 0) (𝓝 b) := by
    have hc : Continuous fun η : ℝ => b.toReal + η := by fun_prop
    have h2 := (ENNReal.continuous_ofReal.comp hc).tendsto 0
    simp only [Function.comp, add_zero, hbr] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto t1 t2 h1

/-- **The least cost is lower semicontinuous** under weak limits of laws along converging schedules,
with no condition on second moments. -/
theorem least_lsc : Y.least P u (ν : Measure (Joint Θ r)) ≤ liminf (fun j => (Y' j).least P u (ν' j : Measure (Joint Θ r))) atTop := by
  have hu2 : 0 < u ^ 2 := by positivity
  refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
  by_cases hbt : b = ⊤
  · rw [hbt]; exact le_top
  obtain ⟨φ, hφ, hl⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hb)
  have hbr : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hbt
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
  obtain ⟨-, D, hD, hDc⟩ := limit_fit (fun j => Y' (φ j)) Y P (fun t h0 h1 => (hC t h0 h1).comp hφ.tendsto_atTop) hu
    (hν.comp hφ.tendsto_atTop) (b := b.toReal) ENNReal.toReal_nonneg (fun j => by rw [hbr]; exact hl j) (η := η) hη
    (s := 0) (a := 0) one_pos (by simp)
  rw [zero_mul, add_zero] at hDc
  refine (iInf₂_le D hD).trans ((ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_left hDc hu2)).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg η), hbr, ENNReal.ofReal_coe_nnreal]
end Main
end Projection.Law
#print axioms Projection.Law.least_lost
#print axioms Projection.Law.least_lsc
