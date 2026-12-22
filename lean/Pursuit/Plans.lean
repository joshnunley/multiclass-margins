import Pursuit.Record
/-! Plans and fitted vectors; plans form a convex set. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}

/-- The final mark and position of a record. -/
def fin (q : ℕ → Mt r) (z : Rec Θ r N) : Joint Θ r :=
  toLp 2 (z.1, ∑ i ∈ Finset.range N, nz i z + ∑ i ∈ Finset.range (N + 1), act (q i) (ct i z))

/-- The size of the controls of a record. -/
def size (z : Rec Θ r N) : ℝ := ∑ i ∈ Finset.range (N + 1), ‖ct i z‖ ^ 2

/-- The energy of a law of records. -/
def energy (π : Measure (Rec Θ r N)) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (size z) ∂π

theorem fin_cont (q : ℕ → Mt r) : Continuous (fin q : Rec Θ r N → Joint Θ r) := by
  have h1 : Continuous fun z : Rec Θ r N => ∑ i ∈ Finset.range N, nz i z := continuous_finsetSum _ fun i _ => nz_cont i
  have h2 : Continuous fun z : Rec Θ r N => ∑ i ∈ Finset.range (N + 1), act (q i) (ct i z) :=
    continuous_finsetSum _ fun i _ => (act (q i)).continuous.comp (ct_cont i)
  exact (WithLp.prod_continuous_toLp 2 Θ (Ev r)).comp (continuous_fst.prodMk (h1.add h2))

theorem size_cont : Continuous (size : Rec Θ r N → ℝ) :=
  continuous_finsetSum _ fun i _ => ((ct_cont i).norm.pow 2)

theorem size_nonneg (z : Rec Θ r N) : 0 ≤ size z := Finset.sum_nonneg fun _ _ => by positivity

/-- The sum of the increments of a record. -/
def total (z : Rec Θ r N) : Ev r := ∑ i ∈ Finset.range N, nz i z

theorem total_cont : Continuous (total : Rec Θ r N → Ev r) := continuous_finsetSum _ fun i _ => nz_cont i

section Walk
variable {b : ℕ → Mt r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Walk N b ρ μ)

/-- The sum of the increments. -/
def Walk.sum (ω : Ω) : Ev r := ∑ i ∈ Finset.range N, Y.g i ω

theorem Walk.total_build (w : ℕ → Ω → Ev r) (ω : Ω) : total (Y.build N (N + 1) w ω) = Y.sum ω := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [nz, dif_pos hi']; exact if_pos hi'

theorem Walk.fin_build (q : ℕ → Mt r) (w : ℕ → Ω → Ev r) (ω : Ω) :
    fin q (Y.build N (N + 1) w ω) = toLp 2 (Y.mark ω, Y.sum ω + mix q N w ω) := by
  have h2 : ∑ i ∈ Finset.range (N + 1), act (q i) (ct i (Y.build N (N + 1) w ω)) = mix q N w ω := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have : ct i (Y.build N (N + 1) w ω) = w i ω := by rw [ct, dif_pos hi']; exact if_pos hi'
    rw [this]
  rw [← Y.total_build w ω, ← h2]; rfl

theorem Walk.size_build (w : ℕ → Ω → Ev r) (ω : Ω) :
    size (Y.build N (N + 1) w ω) = ∑ i ∈ Finset.range (N + 1), ‖w i ω‖ ^ 2 := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have : ct i (Y.build N (N + 1) w ω) = w i ω := by rw [ct, dif_pos hi']; exact if_pos hi'
  rw [this]

theorem sum_sq_int {M : ℕ} {w : ℕ → Ω → Ev r} (hL : ∀ k ≤ M, MemLp (w k) 2 μ) :
    ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range (M + 1), ‖w i ω‖ ^ 2) ∂μ = ENNReal.ofReal (∑ i ∈ Finset.range (M + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ) := by
  have hi (i) (hi : i ∈ Finset.range (M + 1)) : Integrable (fun ω => ‖w i ω‖ ^ 2) μ :=
    (hL i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ hi, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hi)]
  exact Eventually.of_forall fun ω => Finset.sum_nonneg fun _ _ => by positivity

/-- **A plan gives a displacement with the same final law, which costs at most the energy.** -/
theorem Walk.realize {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian) (hT : ∀ k ≤ N, IsUnit (tail (fun i => q i * q i) N k))
    {π : Measure (Rec Θ r N)} (hπ : Plan b ρ π) (he : energy π ≠ ⊤) :
    ∃ X : Ω → Ev r, Measurable[Y.G N] X ∧ MemLp X 2 μ ∧ μ.map (fun ω => (toLp 2 (Y.mark ω, Y.sum ω + X ω) : Joint Θ r)) = π.map (fin q) ∧
      ENNReal.ofReal (frame μ (prices q N) Y.G N X) ≤ energy π := by
  obtain ⟨w, hw, hl⟩ := Y.simulate hπ
  have hbm : Measurable (Y.build N (N + 1) w) :=
    (Y.build_meas le_rfl le_rfl fun j hj => (hw j (Nat.lt_succ_iff.mp hj)).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl).mono (Y.le _) le_rfl
  have hw' (k) (hk : k ≤ N) : Measurable (w k) := (hw k hk).mono (Y.le k) le_rfl
  have h1 : energy π = ∫⁻ ω, ENNReal.ofReal (∑ i ∈ Finset.range (N + 1), ‖w i ω‖ ^ 2) ∂μ := by
    have h2 : energy (μ.map (Y.build N (N + 1) w)) = energy π := by rw [hl]
    rw [← h2, energy, lintegral_map (size_cont.measurable.ennreal_ofReal) hbm]
    simp_rw [Y.size_build]
  have hL (k) (hk : k ≤ N) : MemLp (w k) 2 μ := by
    refine ⟨(hw' k hk).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) (lt_top_iff_ne_top.mpr (h1 ▸ he))
    have h3 : ‖w k ω‖ₑ ^ (ENNReal.toReal 2) = ENNReal.ofReal (‖w k ω‖ ^ 2) := by
      rw [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h3]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun i => ‖w i ω‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)))
  obtain ⟨d1, d2, d3⟩ := mix_frame (μ := μ) Y.mono Y.le hq hT hw hL
  refine ⟨mix q N w, d1, d2, ?_, ?_⟩
  · have e : (fun ω => (toLp 2 (Y.mark ω, Y.sum ω + mix q N w ω) : Joint Θ r)) = fin q ∘ Y.build N (N + 1) w := by
      funext ω; rw [Function.comp, Y.fin_build]
    rw [e, ← Measure.map_map (fin_cont q).measurable hbm, hl]
  · rw [h1, sum_sq_int hL]; exact ENNReal.ofReal_le_ofReal d3

/-- **A displacement gives a plan with the same final law, and its cost as energy.** -/
theorem Walk.record {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian) (hT : ∀ k ≤ N, IsUnit (tail (fun i => q i * q i) N k))
    {X : Ω → Ev r} (hm : Measurable[Y.G N] X) (hX : MemLp X 2 μ) :
    ∃ π : Measure (Rec Θ r N), Plan b ρ π ∧ π.map (fin q) = μ.map (fun ω => (toLp 2 (Y.mark ω, Y.sum ω + X ω) : Joint Θ r)) ∧
      π.map (fun z => (z.1, total z)) = μ.map (fun ω => (Y.mark ω, Y.sum ω)) ∧
      energy π = ENNReal.ofReal (frame μ (prices q N) Y.G N X) := by
  have hqs (k) : (q k * q k).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, (hq k).eq]
  obtain ⟨y, y1, y2, y3, y4⟩ := lift Y.mono Y.le hX hm.stronglyMeasurable.aestronglyMeasurable hqs hT
  let w (i : ℕ) (ω : Ω) : Ev r := act (q i) (y i ω)
  have hw (k : ℕ) : Measurable[Y.G k] (w k) := (act (q k)).continuous.measurable.comp (y1 k).measurable
  have hL (k : ℕ) (_ : k ≤ N) : MemLp (w k) 2 μ := MemLp.act' (y2 k) _
  have hbk {p k : ℕ} (hp : p ≤ k) (hk : k ≤ N) : Measurable[Y.G k] (Y.build p (k + 1) w) :=
    Y.build_meas hp hk fun j hj => (hw j).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl
  have hbm : Measurable (Y.build N (N + 1) w) := (hbk le_rfl le_rfl).mono (Y.le _) le_rfl
  have hcut {k : ℕ} (ω : Ω) : cut k (k + 1) (Y.build N (N + 1) w ω) = Y.build k (k + 1) w ω := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · show (if (i:ℕ) < k then (if (i:ℕ) < N then Y.g i ω else 0) else 0) = if (i:ℕ) < k then Y.g i ω else 0
      rw [if_pos i.2]
    · show (if (i:ℕ) < k + 1 then (if (i:ℕ) < N + 1 then w i ω else 0) else 0) = if (i:ℕ) < k + 1 then w i ω else 0
      rw [if_pos i.2]
  have hnz {k : ℕ} (hk : k < N) (ω : Ω) : nz k (Y.build N (N + 1) w ω) = Y.g k ω := by rw [nz, dif_pos hk]; exact if_pos hk
  refine ⟨μ.map (Y.build N (N + 1) w), ⟨Measure.isProbabilityMeasure_map hbm.aemeasurable, ?_, fun k hk => ?_⟩, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hbm]; exact Y.mark_law
  · rw [Measure.map_map ((cut_cont k (k + 1)).measurable.prodMk (nz_cont k).measurable) hbm,
      Measure.map_map (cut_cont k (k + 1)).measurable hbm]
    have e1 : (fun z => (cut k (k + 1) z, nz k z)) ∘ Y.build N (N + 1) w = fun ω => (Y.build k (k + 1) w ω, Y.g k ω) := by
      funext ω; exact Prod.ext (hcut ω) (hnz hk ω)
    have e2 : cut k (k + 1) ∘ Y.build N (N + 1) w = Y.build k (k + 1) w := funext hcut
    rw [e1, e2, ← Y.g_law k hk]
    exact law_prod (Y.le k) (hbk le_rfl hk.le) ((Y.g_meas k hk).mono (Y.le _) le_rfl) (Y.g_indep k hk)
  · rw [Measure.map_map (fin_cont q).measurable hbm]
    refine Measure.map_congr ?_
    filter_upwards [y3] with ω hω
    rw [Function.comp, Y.fin_build]
    have : mix q N w ω = X ω := by
      rw [← hω]
      exact Finset.sum_congr rfl fun i _ => (act_mul _ _ _).symm
    rw [this]
  · rw [Measure.map_map (measurable_fst.prodMk total_cont.measurable) hbm]
    congr 1
    funext ω
    exact Prod.ext rfl (Y.total_build w ω)
  · rw [energy, lintegral_map (size_cont.measurable.ennreal_ofReal) hbm]
    have e (ω : Ω) : size (Y.build N (N + 1) w ω) = ∑ i ∈ Finset.range (N + 1), ‖w i ω‖ ^ 2 := Y.size_build w ω
    simp_rw [e]
    rw [sum_sq_int hL]
    congr 1
    refine (Finset.sum_congr rfl fun i _ => integral_congr_ae (Eventually.of_forall fun ω => ?_)).trans y4
    show ‖act (q i) (y i ω)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, act_symm (hq i), ← act_mul]
end Walk

section System
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ)

/-- **A plan gives a vector with the same final law, which costs at most the energy.** -/
theorem System.realize {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {π : Measure (Rec Θ r (S.m * n))} (hπ : Plan (S.fb n) ρ π) (he : energy π ≠ ⊤) :
    ∃ D : Ω → Ev r, Y.Fits u (π.map (fin q)) D ∧ ENNReal.ofReal (u ^ 2 * Y.cost D) ≤ energy π := by
  obtain ⟨X, h1, h2, h3, h4⟩ := (Y.walk hn).realize hq (fun k hk => by rw [S.root_tail hn hqq hk]; exact (S.inv_pos _).isUnit) hπ he
  have h1' : Measurable[Y.F S.m] X := by
    have : Measurable[Y.F (((S.m * n : ℕ) : ℝ) / n)] X := h1
    rwa [S.last_date hn] at this
  have hD : MemLp (u⁻¹ • X) 2 μ := h2.const_smul _
  refine ⟨u⁻¹ • X, ⟨h1'.const_smul _, hD, ?_⟩, le_trans (ENNReal.ofReal_le_ofReal ?_) h4⟩
  · rw [← h3]
    congr 1
    funext ω
    rw [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hu, one_smul]
    exact congrArg (fun x => (toLp 2 (Y.mark ω, x + X ω) : Joint Θ r)) (Y.sum_dB hn ω).symm
  · have h5 : frame μ (prices q (S.m * n)) (Y.walk hn).G (S.m * n) X = Y.grid X n := Y.frame_grid hn hqq X
    rw [h5]
    have h6 := mul_le_mul_of_nonneg_left (Y.cost_le_grid hD hn) (sq_nonneg u)
    have h7 : u ^ 2 * Y.grid (u⁻¹ • X) n = Y.grid X n := by
      rw [System.grid, System.grid, ← frame_smul, smul_smul, mul_inv_cancel₀ hu, one_smul]
    rwa [h7] at h6

/-- **A vector gives a plan with the same final law, and its grid cost as energy.** -/
theorem System.record {u : ℝ} {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (hD : Y.Fits u ν D) :
    ∃ π : Measure (Rec Θ r (S.m * n)), Plan (S.fb n) ρ π ∧ π.map (fin q) = ν ∧ energy π = ENNReal.ofReal (u ^ 2 * Y.grid D n) := by
  obtain ⟨hm, hD2, hν⟩ := hD
  have hXm : Measurable[(Y.walk hn).G (S.m * n)] (u • D) := by
    have h1 : Measurable[(Y.walk hn).G (S.m * n)] D := by
      show Measurable[Y.F (((S.m * n : ℕ) : ℝ) / n)] D
      rwa [S.last_date hn]
    exact h1.const_smul u
  obtain ⟨π, h1, h2, -, h3⟩ := (Y.walk hn).record hq (fun k hk => by rw [S.root_tail hn hqq hk]; exact (S.inv_pos _).isUnit) hXm (hD2.const_smul u)
  refine ⟨π, h1, h2.trans ?_, h3.trans ?_⟩
  · rw [← hν]
    congr 1
    funext ω
    exact congrArg (fun x => (toLp 2 (Y.mark ω, x + u • D ω) : Joint Θ r)) (Y.sum_dB hn ω)
  · have h5 : frame μ (prices q (S.m * n)) (Y.walk hn).G (S.m * n) (u • D) = Y.grid (u • D) n := Y.frame_grid hn hqq _
    rw [h5, System.grid, frame_smul]; rfl
end System

/-- **Plans form a convex set.** -/
theorem Plan.mix {b : ℕ → Mt r} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {π₁ π₂ : Measure (Rec Θ r N)} (h₁ : Plan b ρ π₁) (h₂ : Plan b ρ π₂)
    {s t : ℝ≥0∞} (hst : s + t = 1) : Plan b ρ (s • π₁ + t • π₂) := by
  have := h₁.prob
  have := h₂.prob
  refine ⟨⟨by simp [hst]⟩, ?_, fun k hk => ?_⟩
  · rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, h₁.mark, h₂.mark, ← add_smul, hst, one_smul]
  · have hc := (cut_cont (Θ := Θ) (r := r) (N := N) k (k + 1)).measurable
    have hs : s ≠ ⊤ := fun h => by simp [h] at hst
    have ht : t ≠ ⊤ := fun h => by simp [h] at hst
    have : IsProbabilityMeasure (π₁.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hc.aemeasurable
    have : IsProbabilityMeasure (π₂.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hc.aemeasurable
    rw [Measure.map_add _ _ (hc.prodMk (nz_cont k).measurable), Measure.map_add _ _ hc, Measure.map_smul, Measure.map_smul, Measure.map_smul,
      Measure.map_smul, h₁.fresh k hk, h₂.fresh k hk]
    have : IsFiniteMeasure (s • π₁.map (cut k (k + 1))) := Measure.smul_finite _ hs
    have : IsFiniteMeasure (t • π₂.map (cut k (k + 1))) := Measure.smul_finite _ ht
    rw [Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left]

theorem energy_mix (π₁ π₂ : Measure (Rec Θ r N)) (s t : ℝ≥0∞) : energy (s • π₁ + t • π₂) = s * energy π₁ + t * energy π₂ := by
  simp [energy, lintegral_add_measure, lintegral_smul_measure]
end Projection.Law
#print axioms Projection.Law.System.realize
#print axioms Projection.Law.System.record
#print axioms Projection.Law.Plan.mix
