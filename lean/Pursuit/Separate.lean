import Pursuit.PlanLimit
import Pursuit.Reach
import Pursuit.Cooled
import Mathlib.Analysis.LocallyConvex.Separation
/-! A law that passes the maximum tests passes the cost inequality of every schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ)

/-- Mean values of tests and prices above the cost of a fitted vector. -/
def System.reachable {m : ℕ} (u : ℝ) (F : Fin m → Joint Θ r → ℝ) : Set ((Fin m → ℝ) × ℝ) :=
  {p | ∃ (D : Ω → Ev r) (ν : Measure (Joint Θ r)), Y.Fits u ν D ∧ (∀ i, p.1 i = ∫ x, F i x ∂ν) ∧ u ^ 2 * Y.cost D < p.2}

theorem System.fits_prob {u : ℝ} {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (h : Y.Fits u ν D) : IsProbabilityMeasure ν := by
  rw [← h.2.2]
  refine Measure.isProbabilityMeasure_map ?_
  have hmark : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hBm : Measurable (Y.B S.m) := (Y.adapted S.m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have hDm : Measurable D := h.1.mono (Y.F.le _) le_rfl
  exact ((WithLp.prod_continuous_toLp 2 Θ (Ev r)).measurable.comp (hmark.prodMk (hBm.add (hDm.const_smul u)))).aemeasurable

/-- **Costs and laws can be mixed.** -/
theorem System.reachable_convex {m : ℕ} {u : ℝ} (hu : u ≠ 0) {F : Fin m → Joint Θ r → ℝ} {L B : Fin m → ℝ} (hF : ∀ i, BL (L i) (B i) (F i)) :
    Convex ℝ (Y.reachable u F) := by
  rintro p ⟨D, ν, hD, h1, h2⟩ p' ⟨D', ν', hD', h1', h2'⟩ a b ha hb hab
  have hu2 : 0 < u ^ 2 := by positivity
  obtain ⟨n₁, hn₁, hg₁⟩ := Y.grid_le_cost hD.2.1 (ε := (p.2 - u ^ 2 * Y.cost D) / (2 * u ^ 2)) (div_pos (by linarith) (by positivity))
  obtain ⟨n₂, hn₂, hg₂⟩ := Y.grid_le_cost hD'.2.1 (ε := (p'.2 - u ^ 2 * Y.cost D') / (2 * u ^ 2)) (div_pos (by linarith) (by positivity))
  set n := max n₁ n₂ with hn
  have hn0 : 0 < n := hn₁.trans_le (le_max_left _ _)
  have g1 : u ^ 2 * Y.grid D n < p.2 := by
    have h := mul_le_mul_of_nonneg_left (hg₁ n (le_max_left _ _)) hu2.le
    have e : u ^ 2 * (Y.cost D + (p.2 - u ^ 2 * Y.cost D) / (2 * u ^ 2)) = (u ^ 2 * Y.cost D + p.2) / 2 := by field_simp; ring
    rw [e] at h; linarith
  have g2 : u ^ 2 * Y.grid D' n < p'.2 := by
    have h := mul_le_mul_of_nonneg_left (hg₂ n (le_max_right _ _)) hu2.le
    have e : u ^ 2 * (Y.cost D' + (p'.2 - u ^ 2 * Y.cost D') / (2 * u ^ 2)) = (u ^ 2 * Y.cost D' + p'.2) / 2 := by field_simp; ring
    rw [e] at h; linarith
  have g1' : 0 ≤ u ^ 2 * Y.grid D n := mul_nonneg hu2.le ((Y.cost_nonneg hD.2.1).trans (Y.cost_le_grid hD.2.1 hn0))
  have g2' : 0 ≤ u ^ 2 * Y.grid D' n := mul_nonneg hu2.le ((Y.cost_nonneg hD'.2.1).trans (Y.cost_le_grid hD'.2.1 hn0))
  choose q hq hqq using fun k => sq_tilt (S.wt_psd n k)
  obtain ⟨π, hπ, hπν, hπe⟩ := Y.record hn0 hq (fun k _ => hqq k) hD
  obtain ⟨π', hπ', hπν', hπe'⟩ := Y.record hn0 hq (fun k _ => hqq k) hD'
  have hst : ENNReal.ofReal a + ENNReal.ofReal b = 1 := by rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hmix := hπ.mix hπ' hst
  have hen : energy (ENNReal.ofReal a • π + ENNReal.ofReal b • π') = ENNReal.ofReal (a * (u ^ 2 * Y.grid D n) + b * (u ^ 2 * Y.grid D' n)) := by
    rw [energy_mix, hπe, hπe', ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  obtain ⟨E, hE, hEc⟩ := Y.realize hu hn0 hq (fun k _ => hqq k) hmix (by rw [hen]; exact ENNReal.ofReal_ne_top)
  have hlaw : (ENNReal.ofReal a • π + ENNReal.ofReal b • π').map (fin q) = ENNReal.ofReal a • ν + ENNReal.ofReal b • ν' := by
    rw [Measure.map_add _ _ (fin_cont q).measurable, Measure.map_smul, Measure.map_smul, hπν, hπν']
  rw [hlaw] at hE
  have := Y.fits_prob hD
  have := Y.fits_prob hD'
  refine ⟨E, _, hE, fun i => ?_, ?_⟩
  · have hc := (hF i).lipschitz.continuous
    have hi (P : Measure (Joint Θ r)) [IsProbabilityMeasure P] : Integrable (F i) P :=
      Integrable.of_bound hc.measurable.aestronglyMeasurable (B i) (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hF i).bdd x)
    rw [integral_add_measure ((hi ν).smul_measure ENNReal.ofReal_ne_top) ((hi ν').smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    show a * p.1 i + b * p'.1 i = _
    rw [h1, h1']; rfl
  · rw [hen] at hEc
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hEc
    show _ < a * p.2 + b * p'.2
    refine h3.trans_lt ?_
    rcases ha.eq_or_lt with rfl | ha0
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have := mul_lt_mul_of_pos_left g1 ha0
      have := mul_le_mul_of_nonneg_left g2.le hb
      linarith

/-- A test on a law that passes the maximum tests is reached by fitted vectors, up to the budget. -/
theorem System.gap {α u : ℝ} (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Passes (perRow α ρ) ν) {L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Ω → Ev r) (ν' : Measure (Joint Θ r)), Y.Fits u ν' D ∧
      ∫ x, H x ∂(ν : Measure (Joint Θ r)) ≤ u ^ 2 / 2 * S.budget + ∫ x, H x ∂ν' - u ^ 2 / 2 * Y.cost D + ε := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
  obtain ⟨D, d1, d2, d3⟩ := Y.reach hu0 hH hε
  have h1 := (hν L B H hH).trans (S.cooled hα hu hreg hH)
  refine ⟨D, _, ⟨d1, d2, rfl⟩, ?_⟩
  have hmark : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hBm : Measurable (Y.B S.m) := (Y.adapted S.m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have hDm : Measurable D := d1.mono (Y.F.le _) le_rfl
  have hZ : Measurable fun ω => (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω) : Joint Θ r) :=
    (WithLp.prod_continuous_toLp 2 Θ (Ev r)).measurable.comp (hmark.prodMk (hBm.add (hDm.const_smul u)))
  rw [integral_map hZ.aemeasurable hH.lipschitz.continuous.measurable.aestronglyMeasurable]
  linarith

/-- The averages of a law are reached by fitted vectors within a budget `b`. -/
def System.Meets (u b : ℝ) (ν : Measure (Joint Θ r)) : Prop :=
  ∀ {L B : ℝ} {H : Joint Θ r → ℝ}, BL L B H → ∀ ε > 0, ∃ (D : Ω → Ev r) (ν' : Measure (Joint Θ r)), Y.Fits u ν' D ∧
    ∫ x, H x ∂ν ≤ u ^ 2 / 2 * b + ∫ x, H x ∂ν' - u ^ 2 / 2 * Y.cost D + ε

/-- **Separation.** Finitely many tests are matched by a vector within the budget. -/
theorem System.near_law {u b : ℝ} (hu0 : u ≠ 0) (hb : 0 ≤ b) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Y.Meets u b ν) {m : ℕ} {F : Fin m → Joint Θ r → ℝ} {L B : Fin m → ℝ} (hF : ∀ i, BL (L i) (B i) (F i)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (D : Ω → Ev r) (ν' : Measure (Joint Θ r)), Y.Fits u ν' D ∧ u ^ 2 * Y.cost D < u ^ 2 * b + δ ∧
      ∀ i, |∫ x, F i x ∂ν' - ∫ x, F i x ∂(ν : Measure (Joint Θ r))| < δ := by
  set c := u ^ 2 * b with hc
  have hc0 : 0 ≤ c := mul_nonneg (sq_nonneg _) hb
  let y₀ (i : Fin m) : ℝ := ∫ x, F i x ∂(ν : Measure (Joint Θ r))
  let O : Set ((Fin m → ℝ) × ℝ) := Metric.ball y₀ δ ×ˢ Iio (c + δ)
  have hOo : IsOpen O := Metric.isOpen_ball.prod isOpen_Iio
  have hOc : Convex ℝ O := (convex_ball y₀ δ).prod (convex_Iio _)
  by_contra hno
  have hdis : Disjoint O (Y.reachable u F) := by
    rw [Set.disjoint_left]
    rintro p ⟨hp1, hp2⟩ ⟨D, ν', hD, h1, h2⟩
    refine hno ⟨D, ν', hD, h2.trans hp2, fun i => ?_⟩
    have h3 := (dist_pi_lt_iff hδ).mp (Metric.mem_ball.mp hp1) i
    rw [Real.dist_eq, h1] at h3
    exact h3
  obtain ⟨f, s, hf1, hf2⟩ := geometric_hahn_banach_open hOc hOo (Y.reachable_convex hu0 hF) hdis
  let h (i : Fin m) : ℝ := f (Pi.single i 1, 0)
  let κ : ℝ := f (0, 1)
  have hfe (y : Fin m → ℝ) (t : ℝ) : f (y, t) = ∑ i, h i * y i + t * κ := by
    have e : ((y, t) : (Fin m → ℝ) × ℝ) = ∑ i, y i • ((Pi.single i 1 : Fin m → ℝ), (0:ℝ)) + t • ((0 : Fin m → ℝ), (1:ℝ)) := by
      refine Prod.ext ?_ ?_
      · funext j
        simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [e, map_add, map_sum, map_smul, smul_eq_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  set w := ∑ i, h i * y₀ i with hw
  have low {t : ℝ} (ht : t < c + δ) : w + t * κ < s := by
    have := hf1 (y₀, t) ⟨Metric.mem_ball_self hδ, ht⟩
    rwa [hfe] at this
  have hκ : 0 ≤ κ := by
    by_contra hneg
    push Not at hneg
    have h1 := low (t := min c ((s - w) / κ)) (lt_of_le_of_lt (min_le_left _ _) (by linarith))
    have h2 : (s - w) / κ * κ ≤ min c ((s - w) / κ) * κ := mul_le_mul_of_nonpos_right (min_le_right _ _) hneg.le
    rw [div_mul_cancel₀ _ hneg.ne] at h2
    linarith
  have up {D : Ω → Ev r} {ν' : Measure (Joint Θ r)} (hD : Y.Fits u ν' D) : s ≤ ∑ i, h i * ∫ x, F i x ∂ν' + u ^ 2 * Y.cost D * κ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := hf2 (fun i => ∫ x, F i x ∂ν', u ^ 2 * Y.cost D + ε / (κ + 1)) ⟨D, ν', hD, fun _ => rfl, by
      have : 0 < ε / (κ + 1) := by positivity
      simp only; linarith⟩
    rw [hfe, add_mul] at h1
    have h2 : ε / (κ + 1) * κ ≤ ε := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    linarith
  -- the test in the direction of the separation
  have key {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ t * (s - w) ≤ c / 2 + (t * κ - 1 / 2) * C + ε := by
    obtain ⟨D, ν', hD, h1⟩ := hν (comb_BL hF fun i => -t * h i) ε hε
    have := Y.fits_prob hD
    have hcomb (P : Measure (Joint Θ r)) [IsProbabilityMeasure P] : ∫ x, comb (fun i => -t * h i) F x ∂P = -t * ∑ i, h i * ∫ x, F i x ∂P := by
      have hi (i) : Integrable (fun x => -t * h i * F i x) P :=
        (Integrable.of_bound (hF i).lipschitz.continuous.measurable.aestronglyMeasurable (B i)
          (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact (hF i).bdd x)).const_mul _
      unfold comb
      rw [integral_finsetSum _ fun i _ => hi i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul]; ring
    rw [hcomb, hcomb] at h1
    refine ⟨u ^ 2 * Y.cost D, mul_nonneg (sq_nonneg _) (Y.cost_nonneg hD.2.1), ?_⟩
    have h2 := mul_le_mul_of_nonneg_left (up hD) ht.le
    have h3 : -t * ∑ i, h i * ∫ x, F i x ∂(ν : Measure (Joint Θ r)) = -t * w := rfl
    rw [h3] at h1
    have h4 : u ^ 2 / 2 * b = c / 2 := by rw [hc]; ring
    rw [h4] at h1
    linarith
  rcases hκ.eq_or_lt with h0 | hpos
  · have h1 := low (t := c) (by linarith)
    rw [← h0, mul_zero, add_zero] at h1
    obtain ⟨C, hC, h2⟩ := key (t := (c / 2 + 2) / (s - w)) (ε := 1) (div_pos (by linarith) (by linarith)) one_pos
    rw [div_mul_cancel₀ _ (by linarith), ← h0] at h2
    linarith
  · obtain ⟨C, hC, h2⟩ := key (t := 1 / (2 * κ)) (ε := δ / 8) (by positivity) (by positivity)
    have h1 := low (t := c + δ / 2) (by linarith)
    have e1 : 1 / (2 * κ) * κ - 1 / 2 = 0 := by field_simp; ring
    rw [e1, zero_mul, add_zero] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * κ)
    have e2 : 2 * κ * (1 / (2 * κ) * (s - w)) = s - w := by field_simp
    rw [e2] at h3
    nlinarith

/-- A price controls the size of a vector. -/
theorem System.size_le_cost : ∃ c, 0 ≤ c ∧ ∀ D : Ω → Ev r, MemLp D 2 μ → ((1 : Mt r) * second μ D).trace ≤ c * Y.cost D := by
  obtain ⟨c, hc, h⟩ := norm_le_form (S.price_pos 0)
  refine ⟨c, hc, fun D hD => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Y.first_le_cost hD) hc)
  rw [trace_second hD, trace_second hD, ← integral_const_mul]
  refine integral_mono (ip_int hD (MemLp.act' hD 1)) ((ip_int hD (MemLp.act' hD _)).const_mul c) fun ω => ?_
  have h1 : act (1 : Mt r) (D ω) = D ω := by rw [act, map_one]; rfl
  simp only
  rw [h1, real_inner_self_eq_norm_sq]; exact h _

/-- **A law whose averages are reached within a budget is fitted within the budget.** -/
theorem System.meets_cost {u b : ℝ} (hu0 : u ≠ 0) (hb : 0 ≤ b) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Y.Meets u b ν) : Y.least u ν ≤ ENNReal.ofReal b := by
  have hu2 : 0 < u ^ 2 := by positivity
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0:ℝ) < ε := hε
  set η : ℝ := u ^ 2 * (ε / 2) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨e, he⟩ := exists_surjective_nat Idx
  have h1 (k : ℕ) := Y.near_law hu0 hb hν (F := fun j : Fin k => tst (e j)) (fun j => tst_BL (e j)) (δ := min η (1 / ((k:ℝ) + 1))) (by positivity)
  choose D ν' hD hDc hDt using h1
  obtain ⟨c, hc, hcD⟩ := Y.size_le_cost
  have hcost (k) : Y.cost (D k) ≤ b + ε / 2 := by
    have h2 := (hDc k).le.trans (add_le_add le_rfl (min_le_left _ _))
    rw [hη, ← mul_add] at h2
    exact le_of_mul_le_mul_left h2 hu2
  obtain ⟨n, hn, hgrid⟩ := Y.grid_near (c := c * (b + ε / 2)) (by positivity) (half_pos hε')
  have hg (k) : Y.grid (D k) n ≤ b + ε := by
    have := hgrid n le_rfl (D k) (hD k).2.1 ((hcD _ (hD k).2.1).trans (mul_le_mul_of_nonneg_left (hcost k) hc))
    have := hcost k
    linarith
  choose q hq hqq using fun k => sq_tilt (S.wt_psd n k)
  choose π hπ hπν hπe using fun k => Y.record hn hq (fun k _ => hqq k) (hD k)
  let p (k : ℕ) : ProbabilityMeasure (Rec Θ r (S.m * n)) := ⟨π k, (hπ k).prob⟩
  obtain ⟨P, φ, hφ, hlim, hP, hPe⟩ := plans_limit (c := ENNReal.ofReal (u ^ 2 * (b + ε))) ENNReal.ofReal_ne_top p hπ fun k => by
    show energy (π k) ≤ _
    rw [hπe]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hg k) hu2.le)
  -- the limit has the given law
  have hlaw : (P : Measure (Rec Θ r (S.m * n))).map (fin q) = ν := by
    have a1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (fin_cont (Θ := Θ) (N := S.m * n) q)
    have a2 : Tendsto (fun k => (p k).map (fin_cont (Θ := Θ) (N := S.m * n) q).measurable.aemeasurable) atTop (𝓝 ν) := by
      refine member_converge (TopologicalSpace.denseRange_denseSeq (Joint Θ r)) fun i => ?_
      obtain ⟨j, rfl⟩ := he i
      have a3 (k) : ((p k).map (fin_cont (Θ := Θ) (N := S.m * n) q).measurable.aemeasurable : Measure (Joint Θ r)) = ν' k := hπν k
      simp_rw [a3]
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
      filter_upwards [eventually_ge_atTop (max M (j + 1))] with k hk
      have h3 := hDt k ⟨j, lt_of_lt_of_le (Nat.lt_succ_self j) ((le_max_right _ _).trans hk)⟩
      rw [Real.dist_eq]
      refine (h3.trans_le (min_le_right _ _)).trans (lt_of_le_of_lt ?_ hM)
      have h4 : (M:ℝ) ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have a4 := tendsto_nhds_unique a1 (a2.comp hφ.tendsto_atTop)
    exact congrArg (fun Q : ProbabilityMeasure (Joint Θ r) => (Q : Measure (Joint Θ r))) a4
  obtain ⟨E, hE, hEc⟩ := Y.realize hu0 hn hq (fun k _ => hqq k) hP (hPe.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hlaw] at hE
  have h5 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hEc.trans hPe)
  have h6 := le_of_mul_le_mul_left h5 hu2
  refine (iInf₂_le E hE).trans ((ENNReal.ofReal_le_ofReal h6).trans (le_of_eq ?_))
  rw [ENNReal.ofReal_add hb hε'.le, ENNReal.ofReal_coe_nnreal]

/-- **A law that passes the maximum tests passes the cost inequality of the schedule.** -/
theorem System.passes_cost {α u : ℝ} (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Passes (perRow α ρ) ν) : Y.least u ν ≤ ENNReal.ofReal S.budget :=
  Y.meets_cost (by rintro rfl; simp at hu; exact hα.ne hu) S.budget_nonneg fun hH _ hε => Y.gap hα hu hreg hν hH hε
end Projection.Law
#print axioms Projection.Law.System.near_law
#print axioms Projection.Law.System.passes_cost
