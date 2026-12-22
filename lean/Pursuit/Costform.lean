import Pursuit.Separate
import Pursuit.Exists
/-! The cost form of the possible laws, the value at zero temperature as a
problem over schedules, and the inequalities for one schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

section One
variable {S : Sched r} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ)

/-- The square integrable vectors known at the last time. -/
def System.Adm : Type _ := {D : Ω → Ev r // Measurable[Y.F S.m] D ∧ MemLp D 2 μ}

/-- The mean of a test at the end, for a terminal vector. -/
def System.mean (u : ℝ) (H : Joint Θ r → ℝ) (D : Ω → Ev r) : ℝ := ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ

instance : Nonempty Y.Adm := ⟨⟨0, measurable_const, MemLp.zero⟩⟩

theorem System.mean_le {u L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) (D : Ω → Ev r) : |Y.mean u H D| ≤ B := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun ω => H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω))) (C := B)
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hH.bdd _)
  simpa [System.mean] using h

theorem System.gain_bdd {u L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) (b : ℝ) :
    BddAbove (range fun D : Y.Adm => Y.mean u H D.1 - u ^ 2 / 2 * (Y.cost D.1 - b)) := by
  refine ⟨B + u ^ 2 / 2 * b, ?_⟩
  rintro _ ⟨D, rfl⟩
  have h1 := (abs_le.mp (Y.mean_le (u := u) hH D.1)).2
  have h2 := mul_nonneg (by positivity : 0 ≤ u ^ 2 / 2) (Y.cost_nonneg D.2.2)
  simp only; linarith

/-- **The tests for one schedule and price, equation (21).** A law can be fitted at cost `b`
exactly when every bounded Lipschitz average is at most the best reward with penalty. -/
theorem System.single_law {u b : ℝ} (hu : u ≠ 0) (hb : 0 ≤ b) (ν : ProbabilityMeasure (Joint Θ r)) :
    Y.least u ν ≤ ENNReal.ofReal b ↔ ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H →
      ∫ x, H x ∂(ν : Measure (Joint Θ r)) ≤ ⨆ D : Y.Adm, (Y.mean u H D.1 - u ^ 2 / 2 * (Y.cost D.1 - b)) := by
  constructor
  · intro h L B H hH
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hδ : 0 < ε / u ^ 2 := by positivity
    have h1 : Y.least u ν < ENNReal.ofReal (b + ε / u ^ 2) := h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    simp only [System.least, iInf_lt_iff] at h1
    obtain ⟨D, hD, h2⟩ := h1
    have h3 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h2
    have h4 := le_ciSup (Y.gain_bdd (u := u) hH b) ⟨D, hD.1, hD.2.1⟩
    rw [fits_integral Y hD hH]
    have h5 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr h3.le) (by positivity : 0 ≤ u ^ 2 / 2)
    have e : u ^ 2 / 2 * (ε / u ^ 2) = ε / 2 := by field_simp
    rw [e] at h5
    simp only [System.mean] at h4 ⊢
    linarith
  · intro h
    refine Y.meets_cost hu hb fun {L B H} hH ε hε => ?_
    obtain ⟨D, hD⟩ := exists_lt_of_lt_ciSup (lt_of_lt_of_le (sub_lt_self _ hε) (h L B H hH))
    have hf : Y.Fits u (μ.map fun ω => (toLp 2 (Y.mark ω, Y.B S.m ω + u • D.1 ω) : Joint Θ r)) D.1 := ⟨D.2.1, D.2.2, rfl⟩
    refine ⟨D.1, _, hf, ?_⟩
    rw [fits_integral Y hf hH]
    simp only [System.mean] at hD
    linarith
end One

/-- A choice of a process for every schedule. -/
structure Systems.{v} (r : ℕ) {Θ : Type v} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ρ : Measure Θ) where
  Ω : Sched r → Type v
  mΩ : ∀ S, MeasurableSpace (Ω S)
  μ : ∀ S, Measure (Ω S)
  prob : ∀ S, IsProbabilityMeasure (μ S)
  sys : ∀ S, System S ρ (μ S)

attribute [instance] Systems.mΩ Systems.prob

theorem systems_exist (r : ℕ) (ρ : Measure Θ) [IsProbabilityMeasure ρ] : Nonempty (Systems r ρ) := by
  choose Ω m μ hμ Y using fun S : Sched r => system_exists S ρ
  exact ⟨⟨Ω, m, μ, hμ, fun S => (Y S).some⟩⟩

section Zero
variable {ρ : Measure Θ} [IsProbabilityMeasure ρ] {α u L B : ℝ} {H : Joint Θ r → ℝ}

/-- The reward of a schedule and price in equation (22). -/
def Systems.reward (Y : Systems r ρ) (u : ℝ) (H : Joint Θ r → ℝ) (S : Sched r) : ℝ :=
  u ^ 2 / 2 * S.budget + ⨆ D : (Y.sys S).Adm, ((Y.sys S).mean u H D.1 - u ^ 2 / 2 * (Y.sys S).cost D.1)

theorem Systems.gain_bdd (Y : Systems r ρ) (hH : BL L B H) (S : Sched r) :
    BddAbove (range fun D : (Y.sys S).Adm => (Y.sys S).mean u H D.1 - u ^ 2 / 2 * (Y.sys S).cost D.1) := by
  simpa using (Y.sys S).gain_bdd (u := u) hH 0

theorem Systems.zero_le (Y : Systems r ρ) (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) (hH : BL L B H) (S : Sched r) :
    zeroT (perRow α ρ) H ≤ Y.reward u H S := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hα.ne hu
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, h1, h2, h3⟩ := (Y.sys S).reach hu0 hH hε
  have h4 := S.cooled hα hu hreg hH
  have h5 := le_ciSup (Y.gain_bdd (u := u) hH S) ⟨D, h1, h2⟩
  simp only [System.mean] at h5
  rw [Systems.reward]
  simp only [System.mean]
  linarith

/-- **The value at zero temperature, equation (22).** -/
theorem zero_temperature (Y : Systems r ρ) (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) (hH : BL L B H) :
    zeroT (perRow α ρ) H = ⨅ S : Sched r, Y.reward u H S := by
  have : Nonempty (Sched r) := ⟨(Path.trivial r).sched one_pos⟩
  have hlow (S : Sched r) := Y.zero_le hα hu hreg hH S
  refine le_antisymm (le_ciInf hlow) ?_
  have hb : BddBelow (range fun S : Sched r => Y.reward u H S) := ⟨zeroT (perRow α ρ) H, by rintro _ ⟨S, rfl⟩; exact hlow S⟩
  have h1 : ∀ β > 0, ⨅ S : Sched r, Y.reward u H S ≤ perRow α ρ (fun x => β * H x) / β +
      β⁻¹ * (u ^ 2 / 2 * r * Real.log (1 + β ^ 2) + L ^ 2 / 2) := by
    intro β hβ
    set e := β⁻¹ * (u ^ 2 / 2 * r * Real.log (1 + β ^ 2) + L ^ 2 / 2) with he
    have h2 : β * ((⨅ S : Sched r, Y.reward u H S) - e) ≤ perRow α ρ fun x => β * H x := by
      have : Nonempty (Path r) := ⟨Path.trivial r⟩
      refine le_ciInf fun p => ?_
      have h3 : Y.reward u H (p.sched hβ) ≤ β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) + e := by
        have h4 : ⨆ D : (Y.sys (p.sched hβ)).Adm, ((Y.sys (p.sched hβ)).mean u H D.1 - u ^ 2 / 2 * (Y.sys (p.sched hβ)).cost D.1) ≤
            β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) + e - u ^ 2 / 2 * (p.sched hβ).budget := by
          refine ciSup_le fun D => ?_
          have h5 := path_upper hH hβ p (Y.sys (p.sched hβ)) (u := u) D.2.1 D.2.2
          have h6 : β⁻¹ * (u ^ 2 / 2 * (r * Real.log (1 + β ^ 2)) + L ^ 2 / 2) = e := by rw [he]; ring
          rw [h6] at h5
          simp only [System.mean]
          linarith
        rw [Systems.reward]; linarith
      have h4 : (⨅ S : Sched r, Y.reward u H S) - e ≤ β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) := by
        have := (ciInf_le hb (p.sched hβ)).trans h3
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 hβ.le
      have h6 : u ^ 2 * p.A = p.A / α := by rw [hu, inv_mul_eq_div]
      rw [← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul, h6] at h5
      exact h5
    have h6 := div_le_div_of_nonneg_right h2 hβ.le
    rw [mul_div_cancel_left₀ _ hβ.ne'] at h6
    linarith
  have h7 := (hreg.zero_tendsto hH).add (small_error (u ^ 2 / 2 * r) (L ^ 2 / 2))
  rw [add_zero] at h7
  exact ge_of_tendsto h7 ((eventually_gt_atTop (0:ℝ)).mono h1)

/-- **The price inequalities are the maximum tests.** -/
theorem passes_iff_cost (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) (Y : Systems r ρ) (ν : ProbabilityMeasure (Joint Θ r)) :
    Passes (perRow α ρ) ν ↔ ∀ S : Sched r, (Y.sys S).least u ν ≤ ENNReal.ofReal S.budget :=
  ⟨fun h S => (Y.sys S).passes_cost hα hu hreg h, fun h => cost_passes hu hreg Y.sys h⟩
end Zero

section Limit
variable {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

theorem dims {α : ℝ} (hα : 0 < α) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) :
    ∀ᶠ k in atTop, 0 < (d k : ℝ) ∧ (d k : ℝ) ≤ 2 / α * n k := by
  filter_upwards [hd.eventually (lt_mem_nhds (show α / 2 < α by linarith))] with k hk
  have h1 : (0:ℝ) < d k := by
    rcases Nat.eq_zero_or_pos (d k) with h | h
    · rw [h, Nat.cast_zero, div_zero] at hk; linarith
    · exact_mod_cast h
  refine ⟨h1, ?_⟩
  rw [lt_div_iff₀ h1] at hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith

/-- The formula per row. -/
theorem row_limit {α : ℝ} (hα : 0 < α) (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) {ρ : Measure Θ} {H : Joint Θ r → ℝ}
    {θ : ∀ k, Fin (n k) → Θ} {X : ∀ k, Fin (n k) → Fin (d k) → ℝ} (h : Tendsto (logZ σ H θ X) atTop (𝓝 (formula α ρ H))) :
    Tendsto (logInt σ H θ X) atTop (𝓝 (perRow α ρ H)) := by
  have h1 := (hd.inv₀ hα.ne').mul h
  rw [← perRow_eq hα] at h1
  refine h1.congr' ?_
  filter_upwards [dims hα hd] with k hk
  have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n k)
  have e (U : Matrix (Fin (d k)) (Fin r) ℝ) : (n k : ℝ) * avg H (θ k) (X k) U =
      ∑ i, H (sample (θ k) U (X k) i) := by rw [avg, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hd0 := hk.1.ne'
  simp only [logInt, lm, if_neg hn0, logZ, e]
  field_simp

/-- The largest average of a test over frames. -/
def top (H : Joint Θ r → ℝ) (θ : ∀ k, Fin (n k) → Θ) (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) (k : ℕ) : ℝ :=
  ⨆ U : {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1}, avg H (θ k) (X k) U.1

theorem lm_le_top {L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) (hσ : ∀ k, Rotation.Invariant (σ k)) (θ : ∀ k, Fin (n k) → Θ)
    (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    logInt σ (fun x => b * H x) θ X k ≤ b * top H θ X k := by
  have hk : (0:ℝ) < n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n k))
  obtain ⟨C, hC⟩ : ∃ C, ∀ U, |avg H (θ k) (X k) U| ≤ C := (avg_bdd hH (θ k) (X k)).2
  have hbd : BddAbove (range fun U : {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1} => avg H (θ k) (X k) U.1) :=
    ⟨C, by rintro _ ⟨U, rfl⟩; exact (abs_le.mp (hC _)).2⟩
  rw [logInt, lm, if_neg hk.ne', inv_mul_le_iff₀ hk]
  have h1 : ∫ U, Real.exp (n k * avg (fun x => b * H x) (θ k) (X k) U) ∂(σ k) ≤ Real.exp (n k * (b * top H θ X k)) := by
    have h2 := integral_mono_ae ((avg_bdd (hH.scale b) (θ k) (X k)).exp (n k)).int (integrable_const (μ := σ k) (Real.exp (n k * (b * top H θ X k))))
      ((hσ k).frame.mono fun U hU => by
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hk.le)
        rw [avg_mul]
        exact mul_le_mul_of_nonneg_left (le_ciSup hbd ⟨U, hU⟩) hb.le)
    simpa using h2
  have h3 : 0 < ∫ U, Real.exp (n k * avg (fun x => b * H x) (θ k) (X k) U) ∂(σ k) :=
    integral_exp_pos ((avg_bdd (hH.scale b) (θ k) (X k)).exp (n k)).int
  exact (Real.log_le_log h3 h1).trans (le_of_eq (Real.log_exp _))

/-- The largest average converges to the value at zero temperature. -/
theorem top_tendsto {P : (Joint Θ r → ℝ) → ℝ} (hreg : Regular P) {L B M K : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) {H : Joint Θ r → ℝ} (hH : BL L B H)
    (hσ : ∀ k, Rotation.Invariant (σ k)) {θ : ∀ k, Fin (n k) → Θ} {X : ∀ k, Fin (n k) → Fin (d k) → ℝ}
    (hd : ∀ᶠ k in atTop, (d k : ℝ) ≤ K * n k) (hop : ∀ᶠ k in atTop, Op M (X k))
    (hc : ∀ b : ℕ, Tendsto (logInt σ (fun x => ((b:ℝ) + 1) * H x) θ X) atTop (𝓝 (P fun x => ((b:ℝ) + 1) * H x))) :
    Tendsto (top H θ X) atTop (𝓝 (zeroT P H)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (8 * (L * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : L * M * η ≤ ε / 8 := by
    have : L * M * η = L * M / (L * M + 1) * (ε / 8) := by rw [hη]; field_simp
    rw [this]
    have h1 : L * M / (L * M + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  set R := K * r * Real.log (1 + 2 * Real.sqrt r / η) with hR
  have hnat : Tendsto (fun b : ℕ => (b:ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h1 := Metric.tendsto_nhds.mp ((hreg.zero_tendsto hH).comp hnat) (ε / 8) (by positivity)
  have h2 := Metric.tendsto_nhds.mp ((tendsto_const_nhds (x := R)).div_atTop hnat) (ε / 8) (by positivity)
  obtain ⟨b, hb1, hb2⟩ := (h1.and h2).exists
  set β : ℝ := (b:ℝ) + 1 with hβ
  have hβ0 : 0 < β := by positivity
  rw [Real.dist_eq, abs_lt] at hb1 hb2
  simp only [Function.comp] at hb1
  filter_upwards [Metric.tendsto_nhds.mp ((hc b).div_const β) (ε / 8) (by positivity), hd, hop] with k h3 h4 h5
  rw [Real.dist_eq, abs_lt] at h3
  rw [← hβ] at h3
  have low := lm_le_top hH hσ θ X k hβ0
  have low' : logInt σ (fun x => β * H x) θ X k / β ≤ top H θ X k := by rw [div_le_iff₀ hβ0]; linarith
  have hne : Nonempty {U : Matrix (Fin (d k)) (Fin r) ℝ // Uᵀ * U = 1} := by
    obtain ⟨U, hU⟩ := (hσ k).frame.exists; exact ⟨⟨U, hU⟩⟩
  have up : top H θ X k ≤ logInt σ (fun x => β * H x) θ X k / β + L * M * η + R / β := by
    refine ciSup_le fun U => ?_
    have h6 := avg_le_lm (mul_nonneg (abs_nonneg β) hL) hM (hH.scale β) (θ k) h5 (NeZero.ne _) h4 (hσ k) U.2 hη0
    rw [avg_mul, abs_of_pos hβ0] at h6
    have h7 : avg H (θ k) (X k) U.1 ≤ (logInt σ (fun x => β * H x) θ X k + β * L * M * η + R) / β := by
      rw [le_div_iff₀ hβ0]; rw [logInt, hR]; linarith
    refine h7.trans (le_of_eq ?_)
    field_simp
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h3.1, h3.2, hb1.1, hb1.2, hb2.1, hb2.2]

variable {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
  (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (hσ : ∀ k, Rotation.Invariant (σ k))
  {ρ : Measure Θ} [IsProbabilityMeasure ρ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
  (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k))
  (formula_holds : ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → ∀ᵐ ω ∂μ,
    Tendsto (logZ σ H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (formula α ρ H)))
include hα hd formula_holds

theorem row_regular : Regular (perRow (r := r) α ρ) :=
  regular_of_limit (σ := σ) (θ := θ) (X := X) fun L B H hH => (formula_holds L B H hH).mono fun _ h => row_limit hα hd h

include hc hn hu hσ hX hlaw

/-- **The limiting maximum, equation (22).** The largest average of a bounded Lipschitz test over
frames converges almost surely to the least reward over schedules and prices. -/
theorem maximum_formula (Y : Systems r ρ) {L B : ℝ} {H : Joint Θ r → ℝ} (hH : BL L B H) :
    ∀ᵐ ω ∂μ, Tendsto (top H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (⨅ S : Sched r, Y.reward u H S)) := by
  have hreg := row_regular hα hd formula_holds
  rw [← zero_temperature Y hα hu hreg hH]
  have hK : (0:ℝ) ≤ 2 / α := by positivity
  have hdim := (dims hα hd).mono fun k h => h.2
  have hM : 0 ≤ opConst (2 / α) := by rw [opConst]; positivity
  have h1 : ∀ᵐ ω ∂μ, ∀ b : ℕ, Tendsto (logInt σ (fun x => ((b:ℝ) + 1) * H x) (fun k => θ k ω) fun k => X k ω) atTop
      (𝓝 (perRow α ρ fun x => ((b:ℝ) + 1) * H x)) :=
    ae_all_iff.mpr fun b => (formula_holds _ _ _ (hH.scale ((b:ℝ) + 1))).mono fun _ h => row_limit hα hd h
  filter_upwards [h1, op_sure hc hn hK hdim hX hlaw] with ω h2 h3
  exact top_tendsto hreg (le_max_right L 0) hM (hH.mono (le_max_left L 0) le_rfl) hσ hdim h3 h2

/-- **Theorem 7, the cost form.** Almost surely, for every law `ν` the following are equivalent:
`ν` satisfies every price inequality `I(ν) ≤ V`; `ν` is a limit along the full
sequence for some choice of frames; `ν` is a limit along a subsequence. The one
hypothesis that is not proved here is the marked pressure formula. -/
theorem possible_laws_cost (Y : Systems r ρ) : ∀ᵐ ω ∂μ, ∀ ν : ProbabilityMeasure (Joint Θ r), List.TFAE [
      ∀ S : Sched r, (Y.sys S).least u ν ≤ ENNReal.ofReal S.budget,
      ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
        Tendsto (fun k => empP (sample (θ k ω) (U k) (X k ω))) atTop (𝓝 ν),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (U j)ᵀ * U j = 1) ∧
        Tendsto (fun j => empP (sample (θ (φ j) ω) (U j) (X (φ j) ω))) atTop (𝓝 ν)] := by
  have hreg := row_regular hα hd formula_holds
  filter_upwards [possible_laws_marked hc hn hα hd hσ hX hlaw formula_holds] with ω h ν
  have h1 := h ν
  tfae_have 1 ↔ 2 := (passes_iff_cost hα hu hreg Y ν).symm.trans (h1.out 0 1)
  tfae_have 2 ↔ 3 := h1.out 1 2
  tfae_finish
end Limit
end Projection.Law
#print axioms Projection.Law.System.single_law
#print axioms Projection.Law.zero_temperature
#print axioms Projection.Law.maximum_formula
#print axioms Projection.Law.possible_laws_cost
