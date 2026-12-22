import Pursuit.Flow
/-! The grids of a continuous schedule, and plans on them. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- The covariances of the start and of the steps of a grid. -/
def Clock.step (C : Clock r) (n : ℕ) : ℕ → Mt r
  | 0 => C.S 0
  | k + 1 => C.S (((k + 1 : ℕ) : ℝ) / n) - C.S ((k:ℝ) / n)

theorem Clock.step_psd (C : Clock r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n + 1) : (C.step n k).PosSemidef := by
  cases k with
  | zero => exact C.root
  | succ k => exact C.mono _ _ (frac_mem hn (by omega)).1 (frac_mono n (Nat.le_succ k)) (frac_mem hn (by omega)).2

namespace Price
variable (P : Price r)

/-- Weights with tails the inverse prices. Nothing is spent before the start. -/
def wt (n : ℕ) : ℕ → Mt r
  | 0 => 0
  | k + 1 => if k < n then (P.K ((k:ℝ) / n))⁻¹ - (P.K (((k + 1 : ℕ) : ℝ) / n))⁻¹ else (P.K 1)⁻¹

theorem wt_psd {n : ℕ} (hn : 0 < n) (k : ℕ) : (P.wt n k).PosSemidef := by
  cases k with
  | zero => exact PosSemidef.zero
  | succ k =>
    show (if k < n then _ else _ : Mt r).PosSemidef
    split_ifs with h
    · exact inv_sub_psd (P.posd (frac_mem hn h.le).1 (frac_mem hn h.le).2)
        (P.mono _ _ (frac_mem hn h.le).1 (frac_mono n (Nat.le_succ k)) (frac_mem hn h).2)
    · exact (P.posd zero_le_one le_rfl).inv.posSemidef

theorem tail_succ {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) : tail (P.wt n) (n + 1) (k + 1) = (P.K ((k:ℝ) / n))⁻¹ := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [frac_last hn, tail, Finset.sum_Ico_succ_top (le_refl _), Finset.Ico_self, Finset.sum_empty, zero_add]
    exact if_neg (lt_irrefl n)
  | of_succ k hk ih =>
    have h1 : P.wt n (k + 1) = (P.K ((k:ℝ) / n))⁻¹ - (P.K (((k + 1 : ℕ) : ℝ) / n))⁻¹ := if_pos hk
    rw [tail_step _ (by omega), ih, h1, sub_add_cancel]

theorem tail_zero {n : ℕ} (hn : 0 < n) : tail (P.wt n) (n + 1) 0 = (P.K 0)⁻¹ := by
  rw [tail_step _ (Nat.zero_le _), P.tail_succ hn (Nat.zero_le n), Nat.cast_zero, zero_div]
  exact zero_add _

theorem tail_unit {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n + 1) : IsUnit (tail (P.wt n) (n + 1) k) := by
  cases k with
  | zero => rw [P.tail_zero hn]; exact P.pos.inv.isUnit
  | succ k => rw [P.tail_succ hn (by omega)]; exact (P.posd (frac_mem hn (by omega)).1 (frac_mem hn (by omega)).2).inv.isUnit

theorem inv_inv' {M : Mt r} (hM : M.PosDef) : (M⁻¹)⁻¹ = M := Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hM.isUnit)

/-- Roots of the weights. -/
theorem roots {n : ℕ} (hn : 0 < n) : ∃ q : ℕ → Mt r, (∀ k, (q k).IsHermitian) ∧ (fun k => q k * q k) = P.wt n := by
  choose q hq hqq using fun k => sq_tilt (P.wt_psd hn k)
  exact ⟨q, hq, funext hqq⟩
end Price

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {C : Clock r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C ρ μ) (P : Price r)

namespace Flow

/-- What is known at the dates of a grid. Before the start only the mark and the seed are known. -/
@[reducible] def known (n : ℕ) : ℕ → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap (fun ω => (Y.mark ω, Y.seed ω)) inferInstance
  | k + 1 => Y.F ((k:ℝ) / n)

/-- The start and the increments on a grid. -/
def incr (n : ℕ) : ℕ → Ω → Ev r
  | 0 => Y.B 0
  | k + 1 => Y.B (((k + 1 : ℕ) : ℝ) / n) - Y.B ((k:ℝ) / n)

theorem at_zero (n : ℕ) : Y.F (((0 : ℕ) : ℝ) / n) = Y.F 0 := by rw [Nat.cast_zero, zero_div]

/-- A process at the dates of a grid. -/
def walk {n : ℕ} (hn : 0 < n) : Walk (n + 1) (C.step n) ρ μ where
  G := Y.known n
  mono := by
    refine monotone_nat_of_le_succ fun k => ?_
    cases k with
    | zero =>
      show _ ≤ Y.F (((0 : ℕ) : ℝ) / n)
      rw [Y.at_zero n]
      exact (Y.mark_meas.prodMk Y.seed_meas).comap_le
    | succ k => exact Y.F.mono (frac_mono n (Nat.le_succ k))
  le k := by
    cases k with
    | zero => exact (Y.mark_meas.prodMk Y.seed_meas).comap_le.trans (Y.F.le 0)
    | succ k => exact Y.F.le _
  g := Y.incr n
  g_meas k hk := by
    cases k with
    | zero =>
      show Measurable[Y.F (((0 : ℕ) : ℝ) / n)] (Y.B 0)
      rw [Y.at_zero n]; exact Y.adapted 0 le_rfl zero_le_one
    | succ k =>
      have d1 := frac_mem hn (show k + 1 ≤ n by omega)
      have d0 := frac_mem hn (show k ≤ n by omega)
      exact sub_meas (Y.adapted _ d1.1 d1.2) ((Y.adapted _ d0.1 d0.2).mono (Y.F.mono (frac_mono n (Nat.le_succ k))) le_rfl)
  g_law k hk := by
    cases k with
    | zero => exact Y.start_law
    | succ k => exact Y.law _ _ (frac_mem hn (by omega)).1 (frac_mono n (Nat.le_succ k)) (frac_mem hn (by omega)).2
  g_indep k hk := by
    cases k with
    | zero => exact (IndepFun_iff_Indep _ _ _).mp Y.start_indep
    | succ k => exact Y.indep _ _ (frac_mem hn (by omega)).1 (frac_mono n (Nat.le_succ k)) (frac_mem hn (by omega)).2
  mark := Y.mark
  seed := Y.seed
  mark_meas := measurable_fst.comp (comap_measurable (fun ω => (Y.mark ω, Y.seed ω)))
  mark_law := Y.mark_law
  seed_meas := measurable_snd.comp (comap_measurable (fun ω => (Y.mark ω, Y.seed ω)))
  seed_law := Y.seed_law
  seed_indep := Y.seed_indep

theorem walk_sum {n : ℕ} (hn : 0 < n) (ω : Ω) : (Y.walk hn).sum ω = Y.B 1 ω := by
  show ∑ i ∈ Finset.range (n + 1), Y.incr n i ω = _
  rw [Finset.sum_range_succ']
  have h := Finset.sum_range_sub (fun k : ℕ => Y.B ((k:ℝ) / n) ω) n
  rw [frac_last hn, Nat.cast_zero, zero_div] at h
  have h2 : ∑ i ∈ Finset.range n, Y.incr n (i + 1) ω = Y.B 1 ω - Y.B 0 ω := by rw [← h]; rfl
  rw [h2]
  show Y.B 1 ω - Y.B 0 ω + Y.B 0 ω = _
  rw [sub_add_cancel]

theorem last_law : μ.map (Y.B 1) = gau 1 := by
  have h0 : Measurable (Y.B 0) := (Y.adapted 0 le_rfl zero_le_one).mono (Y.F.le _) le_rfl
  have h1 : Measurable (Y.B 1) := (Y.adapted 1 zero_le_one le_rfl).mono (Y.F.le _) le_rfl
  have hi : IndepFun (Y.B 1 - Y.B 0) (Y.B 0) μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_right (Y.indep 0 1 le_rfl zero_le_one le_rfl) (Y.adapted 0 le_rfl zero_le_one).comap_le
  have h2 := hi.map_add_eq_map_conv_map (h1.sub h0) h0
  rw [sub_add_cancel, Y.law 0 1 le_rfl zero_le_one le_rfl, Y.start_law, gau_conv (C.mono 0 1 le_rfl zero_le_one le_rfl) C.root,
    sub_add_cancel, C.last] at h2
  exact h2

/-- The cost of a grid in terms of the walk. -/
theorem walk_frame {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hqq : (fun k => q k * q k) = P.wt n) (X : Ω → Ev r) :
    frame μ (prices q (n + 1)) (Y.walk hn).G (n + 1) X = Y.grid P X n := by
  have e0 : prices q (n + 1) 0 = P.K 0 := by rw [prices, hqq, P.tail_zero hn, Price.inv_inv' P.pos]
  have e1 {k : ℕ} (hk : k ≤ n) : prices q (n + 1) (k + 1) = P.K ((k:ℝ) / n) := by
    rw [prices, hqq, P.tail_succ hn hk, Price.inv_inv' (P.posd (frac_mem hn hk).1 (frac_mem hn hk).2)]
  rw [Y.grid_split P X n, frame, e0, Finset.sum_range_succ', e1 (Nat.zero_le n), e0, Nat.cast_zero, zero_div, sub_self,
    Matrix.zero_mul, Matrix.trace_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [e1 hj', e1 hj'.le]; rfl

theorem grid_smul (u : ℝ) (D : Ω → Ev r) (n : ℕ) : Y.grid P (u • D) n = u ^ 2 * Y.grid P D n := frame_smul _ _ _ _ _

variable {P}

/-- A plan gives a vector with the same final law, which costs at most the energy. -/
theorem realize {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : (fun k => q k * q k) = P.wt n) {π : Measure (Rec Θ r (n + 1))} (hπ : Plan (C.step n) ρ π) (he : energy π ≠ ⊤) :
    ∃ D : Ω → Ev r, Y.Fits u (π.map (fin q)) D ∧ ENNReal.ofReal (u ^ 2 * Y.cost P D) ≤ energy π := by
  obtain ⟨X, h1, h2, h3, h4⟩ := (Y.walk hn).realize hq (fun k hk => by rw [hqq]; exact P.tail_unit hn hk) hπ he
  have h1' : Measurable[Y.F 1] X := by
    have : Measurable[Y.F ((n:ℝ) / n)] X := h1
    rwa [frac_last hn] at this
  have hD : MemLp (u⁻¹ • X) 2 μ := h2.const_smul _
  refine ⟨u⁻¹ • X, ⟨h1'.const_smul _, hD, ?_⟩, le_trans (ENNReal.ofReal_le_ofReal ?_) h4⟩
  · rw [← h3]
    congr 1
    funext ω
    rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hu, one_smul]
    exact congrArg (fun x => (toLp 2 (Y.mark ω, x + X ω) : Joint Θ r)) (Y.walk_sum hn ω).symm
  · rw [Y.walk_frame P hn hqq]
    have h6 := mul_le_mul_of_nonneg_left (Y.cost_le_grid P hD hn) (sq_nonneg u)
    rwa [← Y.grid_smul, smul_smul, mul_inv_cancel₀ hu, one_smul] at h6

/-- A vector gives a plan with the same final law, and its grid cost as energy. -/
theorem record {u : ℝ} {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : (fun k => q k * q k) = P.wt n) {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (hD : Y.Fits u ν D) :
    ∃ π : Measure (Rec Θ r (n + 1)), Plan (C.step n) ρ π ∧ π.map (fin q) = ν ∧ π.map total = gau 1 ∧
      energy π = ENNReal.ofReal (u ^ 2 * Y.grid P D n) := by
  obtain ⟨hm, hD2, hν⟩ := hD
  have hXm : Measurable[(Y.walk hn).G (n + 1)] (u • D) := by
    have h1 : Measurable[(Y.walk hn).G (n + 1)] D := by
      show Measurable[Y.F ((n:ℝ) / n)] D
      rwa [frac_last hn]
    exact h1.const_smul u
  obtain ⟨π, h1, h2, h3, h4⟩ := (Y.walk hn).record hq (fun k hk => by rw [hqq]; exact P.tail_unit hn hk) hXm (hD2.const_smul u)
  have hs : (Y.walk hn).sum = Y.B 1 := funext (Y.walk_sum hn)
  refine ⟨π, h1, h2.trans ?_, ?_, h4.trans ?_⟩
  · rw [← hν]
    congr 1
    funext ω
    exact congrArg (fun x => (toLp 2 (Y.mark ω, x + u • D ω) : Joint Θ r)) (Y.walk_sum hn ω)
  · have h3' : π.map (fun z => (z.1, total z)) = μ.map (fun ω => (Y.mark ω, Y.B 1 ω)) := by rw [h3, hs]; rfl
    have h5 := congrArg (Measure.map Prod.snd) h3'
    have hB : Measurable (Y.B 1) := (Y.adapted 1 zero_le_one le_rfl).mono (Y.F.le _) le_rfl
    have hK : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
    rw [Measure.map_map measurable_snd (measurable_fst.prodMk total_cont.measurable), Measure.map_map measurable_snd (hK.prodMk hB)] at h5
    exact (show π.map total = _ from h5).trans Y.last_law
  · rw [Y.walk_frame P hn hqq, Y.grid_smul]

/-- A fitted law has finite second moments. -/
theorem Fits.memLp {u : ℝ} {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (h : Y.Fits u ν D) : MemLp (fun z : Joint Θ r => z.snd) 2 ν := by
  obtain ⟨hm, hD, hν⟩ := h
  have hB : Measurable (Y.B 1) := (Y.adapted 1 zero_le_one le_rfl).mono (Y.F.le _) le_rfl
  have hK : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hD' : Measurable D := hm.mono (Y.F.le _) le_rfl
  have hc : Continuous fun p : Θ × Ev r => (toLp 2 p : Joint Θ r) := WithLp.prod_continuous_toLp 2 Θ (Ev r)
  have hZ : Measurable fun ω => (toLp 2 (Y.mark ω, Y.B 1 ω + u • D ω) : Joint Θ r) := hc.measurable.comp (hK.prodMk (hB.add (hD'.const_smul u)))
  have hB2 : MemLp (Y.B 1) 2 μ := by
    have h1 : MemLp id 2 (μ.map (Y.B 1)) := by rw [Y.last_law]; exact IsGaussian.memLp_two_id
    exact h1.comp_of_map hB.aemeasurable
  have hs : Continuous fun z : Joint Θ r => z.snd := WithLp.prod_continuous_ofLp 2 Θ (Ev r) |>.snd
  rw [← hν, memLp_map_measure_iff hs.aestronglyMeasurable hZ.aemeasurable]
  exact hB2.add (hD.const_smul u)
end Flow
end Projection.Law
#print axioms Projection.Law.Flow.realize
#print axioms Projection.Law.Flow.record
#print axioms Projection.Law.Flow.Fits.memLp
