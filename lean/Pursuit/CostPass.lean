import Pursuit.Fit
import Pursuit.PathSched
import Pursuit.Limits
/-! A law that passes every cost inequality passes the maximum tests. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

section Scale
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]

theorem lm_scale {β : ℝ} (hβ : 0 < β) (s : ℝ) (γ : Measure F) (f : F → ℝ) :
    lm (β * s) γ f = β⁻¹ * lm s γ fun g => β * f g := by
  by_cases h : s = 0
  · subst h
    simp only [lm, mul_zero, if_true]
    rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hβ.ne', one_mul]
  · rw [lm, lm, if_neg (mul_ne_zero hβ.ne' h), if_neg h, mul_inv, mul_assoc]
    congr 4
    funext g; congr 1; ring

theorem chain_scale {β : ℝ} (hβ : 0 < β) : ∀ (l : List (ℝ × Measure F)) (f : F → ℝ) (x : F),
    chain (l.map fun s => (β * s.1, s.2)) f x = β⁻¹ * chain l (fun y => β * f y) x
  | [], f, x => by simp [chain, ← mul_assoc, inv_mul_cancel₀ hβ.ne']
  | s :: l, f, x => by
    simp only [List.map_cons, chain]
    rw [lm_scale hβ]
    congr 2
    funext g
    rw [chain_scale hβ l f, ← mul_assoc, mul_inv_cancel₀ hβ.ne', one_mul]
end Scale

variable {r : ℕ}

theorem trace_mul_nonneg {K a : Mt r} (hK : K.PosSemidef) (ha : a.PosSemidef) : 0 ≤ (K * a).trace := by
  obtain ⟨q, h1, h2⟩ := sq_tilt ha
  have h3 := hK.mul_mul_conjTranspose_same q
  rw [h1.eq] at h3
  rw [← h2, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact h3.trace_nonneg

theorem Sched.budget_nonneg (S : Sched r) : 0 ≤ S.budget :=
  Finset.sum_nonneg fun j _ => intervalIntegral.integral_nonneg (by linarith) fun t _ =>
    trace_mul_nonneg (S.price_pos t).posSemidef (S.psd j)

/-- The path with no jump. -/
def Path.trivial (r : ℕ) : Path r where
  l := 0
  s _ := 0
  q _ := 0
  start := rfl
  increasing i j h := absurd (Fin.lt_def.mp h) (by have := i.2; have := j.2; omega)
  below _ := zero_lt_one
  psd := PosSemidef.zero
  mono i := i.elim0
  last := by rw [sub_zero]; exact PosDef.one

instance : Nonempty (Path r) := ⟨Path.trivial r⟩

theorem Path.sched_steps (p : Path r) {β : ℝ} (hβ : 0 < β) :
    coarse (p.sched hβ).lam (p.sched hβ).a (p.sched hβ).m = p.steps.map fun s => (β * s.1, s.2) := by
  show (List.range (p.l + 1 + 1)).map (fun j => (β * p.tm j, gau (p.jump j + if j = p.l + 1 then 1 - p.q (Fin.last p.l) else 0))) = _
  rw [List.range_succ, List.map_append, Path.steps, List.map_append]
  congr 1
  · refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < p.l + 1 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [if_neg (by omega), add_zero, tm, dif_pos hi, jump, dif_pos hi]
  · simp [p.tm_out (Nat.lt_succ_self _), p.jump_out (Nat.lt_succ_self _)]

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ] {L B : ℝ} {H : Joint Θ r → ℝ}

theorem fits_integral {S : Sched r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} (Y : System S ρ μ) {u : ℝ}
    {ν : Measure (Joint Θ r)} {D : Ω → Ev r} (h : Y.Fits u ν D) (hH : BL L B H) :
    ∫ x, H x ∂ν = ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ := by
  obtain ⟨h1, _, h3⟩ := h
  rw [← h3]
  refine integral_map ?_ hH.lipschitz.continuous.aestronglyMeasurable
  have a1 : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have a2 : Measurable (Y.B S.m) := (Y.adapted S.m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have a3 : Measurable D := h1.mono (Y.F.le _) le_rfl
  exact ((WithLp.prod_continuous_toLp 2 Θ (Ev r)).measurable.comp (a1.prodMk (a2.add (a3.const_smul u)))).aemeasurable

/-- The reward of a control is at most its cost plus the recursion of the schedule. -/
theorem control_bound (hH : BL L B H) {β : ℝ} (hβ : 0 < β) {S : Sched r} (hC : S.final = β⁻¹ • 1) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : System S ρ μ) {u : ℝ} {D : Ω → Ev r}
    (hDm : Measurable[Y.F S.m] D) (hD : MemLp D 2 μ) :
    ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ ≤
      u ^ 2 / 2 * Y.cost D + (value (coarse S.lam S.a S.m) ρ H + L ^ 2 / (2 * β)) := by
  set c := L ^ 2 / (2 * β) with hc
  have hcb : c = β⁻¹ * (L ^ 2 / 2) := by rw [hc]; field_simp
  have hgood := coarse_good S.nonneg S.a S.m
  have key : ∀ ε > 0, ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ ≤
      u ^ 2 / 2 * (Y.cost D + ε) + (value (coarse S.lam S.a S.m) ρ H + c) := by
    intro ε hε
    obtain ⟨n, hn, h4⟩ := Y.grid_le_cost hD hε
    have h5 := h4 n le_rfl
    have hT (θ : Θ) : Tame L (B + |c|) fun x => H (toLp 2 (θ, x)) + c := by
      refine ⟨fun x y => ?_, fun x => ?_⟩
      · have := (hH.section θ).lip x y; linarith
      · exact (abs_add_le _ _).trans (add_le_add ((hH.section θ).bdd x) le_rfl)
    have h6 := Y.fit_le u hD hDm hH (f := fun θ x => H (toLp 2 (θ, x)) + c) ((test_meas hH).add_const c) hT
      (fun θ x v => by
        have e : act S.final v = β⁻¹ • v := by
          rw [hC, act_smul, act, map_one]; rfl
        have h7 := (hH.section θ).lip (x + act S.final v) x
        rw [e, inner_smul_right, real_inner_self_eq_norm_sq]
        rw [e, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ.le)] at h7
        have h8 : L * (β⁻¹ * ‖v‖) - β⁻¹ * ‖v‖ ^ 2 / 2 ≤ c := by
          rw [hcb]
          have : 0 ≤ β⁻¹ * (L - ‖v‖) ^ 2 := mul_nonneg (inv_nonneg.mpr hβ.le) (sq_nonneg _)
          nlinarith
        linarith) hn
    have h9 : ∫ θ, chain (coarse S.lam S.a S.m) (fun x => H (toLp 2 (θ, x)) + c) 0 ∂ρ ≤ value (coarse S.lam S.a S.m) ρ H + c := by
      have i1 := (hH.recursion hgood).integrable ρ
      have i2 : Bdd fun θ => chain (coarse S.lam S.a S.m) (fun x => H (toLp 2 (θ, x)) + c) 0 :=
        ⟨(chain_meas (f := fun θ x => H (toLp 2 (θ, x)) + c) ((test_meas hH).add_const c) hgood).comp
          (measurable_id.prodMk measurable_const), B + |c|,
          fun θ => (chain_tame (hT θ) hgood).bdd 0⟩
      calc _ ≤ ∫ θ, (chain (coarse S.lam S.a S.m) (fun x => H (toLp 2 (θ, x))) 0 + c) ∂ρ :=
            integral_mono i2.int (i1.add (integrable_const _)) fun θ => chain_le (hT θ) (hH.section θ) hgood fun u => le_rfl
        _ = _ := by rw [integral_add i1 (integrable_const _)]; simp [value]
    have h10 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ u ^ 2 / 2)
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := key (ε / (u ^ 2 + 1)) (by positivity)
  have e : u ^ 2 / 2 * (Y.cost D + ε / (u ^ 2 + 1)) = u ^ 2 / 2 * Y.cost D + u ^ 2 / (u ^ 2 + 1) * (ε / 2) := by
    field_simp
  have e2 : u ^ 2 / (u ^ 2 + 1) * (ε / 2) ≤ 1 * (ε / 2) :=
    mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by linarith)
  linarith

/-- One cost inequality bounds an average by the recursion of its schedule. -/
theorem cost_bound (hH : BL L B H) {β : ℝ} (hβ : 0 < β) {S : Sched r} (hC : S.final = β⁻¹ • 1) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : System S ρ μ) {u : ℝ} {ν : Measure (Joint Θ r)}
    (h : Y.least u ν ≤ ENNReal.ofReal S.budget) :
    ∫ x, H x ∂ν ≤ u ^ 2 / 2 * S.budget + (value (coarse S.lam S.a S.m) ρ H + L ^ 2 / (2 * β)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hb := S.budget_nonneg
  have hδ : 0 < ε / (u ^ 2 + 1) := by positivity
  have h1 : Y.least u ν < ENNReal.ofReal (S.budget + ε / (u ^ 2 + 1)) :=
    h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  simp only [System.least, iInf_lt_iff] at h1
  obtain ⟨D, hD, h2⟩ := h1
  have h3 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h2
  have h4 := control_bound hH hβ hC Y (u := u) hD.1 hD.2.1
  rw [← fits_integral Y hD hH] at h4
  have h5 := mul_le_mul_of_nonneg_left h3.le (by positivity : 0 ≤ u ^ 2 / 2)
  have e : u ^ 2 / 2 * (S.budget + ε / (u ^ 2 + 1)) = u ^ 2 / 2 * S.budget + u ^ 2 / (u ^ 2 + 1) * (ε / 2) := by
    field_simp
  have e2 : u ^ 2 / (u ^ 2 + 1) * (ε / 2) ≤ 1 * (ε / 2) :=
    mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by linarith)) (by linarith)
  linarith

/-- One cost inequality bounds an average by the pressure at one temperature. -/
theorem cost_test (hH : BL L B H) {β : ℝ} (hβ : 0 < β) (p : Path r) {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : System (p.sched hβ) ρ μ) {u : ℝ} {ν : Measure (Joint Θ r)}
    (h : Y.least u ν ≤ ENNReal.ofReal (p.sched hβ).budget) :
    ∫ x, H x ∂ν ≤ β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) +
      β⁻¹ * (u ^ 2 / 2 * (r * Real.log (1 + β ^ 2)) + L ^ 2 / 2) := by
  have h1 := cost_bound hH hβ (S := p.sched hβ) rfl Y h
  have hcb : L ^ 2 / (2 * β) = β⁻¹ * (L ^ 2 / 2) := by field_simp
  have h2 : value (coarse (p.sched hβ).lam (p.sched hβ).a (p.sched hβ).m) ρ H = β⁻¹ * value p.steps ρ fun x => β * H x := by
    rw [value, value, ← integral_const_mul, p.sched_steps hβ]
    exact integral_congr_ae (Eventually.of_forall fun θ => chain_scale hβ _ _ _)
  have h3 := mul_le_mul_of_nonneg_left (p.sched_budget_le hβ) (by positivity : 0 ≤ u ^ 2 / 2)
  rw [h2, hcb] at h1
  refine h1.trans (le_trans (add_le_add h3 le_rfl) (le_of_eq ?_))
  ring

/-- The value of a schedule made from a path is at most the pressure of the path, with a small error. -/
theorem path_upper (hH : BL L B H) {β : ℝ} (hβ : 0 < β) (p : Path r) {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (Y : System (p.sched hβ) ρ μ) {u : ℝ} {D : Ω → Ev r} (hDm : Measurable[Y.F (p.sched hβ).m] D) (hD : MemLp D 2 μ) :
    u ^ 2 / 2 * (p.sched hβ).budget + (∫ ω, H (toLp 2 (Y.mark ω, Y.B (p.sched hβ).m ω + u • D ω)) ∂μ - u ^ 2 / 2 * Y.cost D) ≤
      β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) + β⁻¹ * (u ^ 2 / 2 * (r * Real.log (1 + β ^ 2)) + L ^ 2 / 2) := by
  have h1 := control_bound hH hβ (S := p.sched hβ) rfl Y (u := u) hDm hD
  have hcb : L ^ 2 / (2 * β) = β⁻¹ * (L ^ 2 / 2) := by field_simp
  have h2 : value (coarse (p.sched hβ).lam (p.sched hβ).a (p.sched hβ).m) ρ H = β⁻¹ * value p.steps ρ fun x => β * H x := by
    rw [value, value, ← integral_const_mul, p.sched_steps hβ]
    exact integral_congr_ae (Eventually.of_forall fun θ => chain_scale hβ _ _ _)
  have h3 := mul_le_mul_of_nonneg_left (p.sched_budget_le hβ) (by positivity : 0 ≤ u ^ 2 / 2)
  rw [h2, hcb] at h1
  have e : β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) + β⁻¹ * (u ^ 2 / 2 * (r * Real.log (1 + β ^ 2)) + L ^ 2 / 2) =
      u ^ 2 / 2 * (β⁻¹ * (2 * p.A + r * Real.log (1 + β ^ 2))) + (β⁻¹ * (value p.steps ρ fun x => β * H x) + β⁻¹ * (L ^ 2 / 2)) := by ring
  rw [e]
  have h4 : u ^ 2 / 2 * (p.sched hβ).budget ≤ u ^ 2 / 2 * (β⁻¹ * (2 * p.A + r * Real.log (1 + β ^ 2))) := h3.trans (le_of_eq (by ring))
  linarith

theorem small_error (a b : ℝ) : Tendsto (fun β : ℝ => β⁻¹ * (a * Real.log (1 + β ^ 2) + b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun β : ℝ => Real.log (1 + β ^ 2) / β) atTop (𝓝 0) := by
    have h2 : Tendsto (fun β : ℝ => 2 * Real.log 2 / β + 2 * (Real.log β ^ 1 / (1 * β + 0))) atTop (𝓝 0) := by
      have a1 : Tendsto (fun β : ℝ => 2 * Real.log 2 / β) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
      have a2 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).const_mul 2
      simpa using a1.add a2
    refine squeeze_zero' ?_ ?_ h2
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with β hβ
      exact div_nonneg (Real.log_nonneg (by nlinarith [sq_nonneg β])) hβ.le
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with β hβ
      have h0 : 0 < β := by linarith
      have h3 : Real.log (1 + β ^ 2) ≤ 2 * Real.log 2 + 2 * Real.log β := by
        have : Real.log (1 + β ^ 2) ≤ Real.log ((2 * β) ^ 2) := Real.log_le_log (by positivity) (by nlinarith)
        rw [Real.log_pow, Real.log_mul two_ne_zero h0.ne'] at this
        push_cast at this; linarith
      have h4 := div_le_div_of_nonneg_right h3 h0.le
      refine h4.trans (le_of_eq ?_)
      field_simp; ring
  have h5 : Tendsto (fun β : ℝ => a * (Real.log (1 + β ^ 2) / β) + b / β) atTop (𝓝 0) := by
    have := (h1.const_mul a).add ((tendsto_const_nhds (x := b)).div_atTop tendsto_id)
    simpa using this
  refine h5.congr fun β => ?_
  rw [div_eq_mul_inv, div_eq_mul_inv]; ring

/-- **A law that passes every cost inequality passes the maximum tests.** -/
theorem cost_passes {α u : ℝ} (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ))
    {Ω : Sched r → Type*} [∀ S, MeasurableSpace (Ω S)] {μ : ∀ S, Measure (Ω S)} [∀ S, IsProbabilityMeasure (μ S)]
    (Y : ∀ S, System S ρ (μ S)) {ν : ProbabilityMeasure (Joint Θ r)}
    (h : ∀ S, (Y S).least u (ν : Measure (Joint Θ r)) ≤ ENNReal.ofReal S.budget) : Passes (perRow α ρ) ν := by
  intro L B H hH
  have h1 : ∀ β > 0, ∫ x, H x ∂(ν : Measure (Joint Θ r)) ≤ perRow α ρ (fun x => β * H x) / β +
      β⁻¹ * (u ^ 2 / 2 * r * Real.log (1 + β ^ 2) + L ^ 2 / 2) := by
    intro β hβ
    have h2 : β * (∫ x, H x ∂(ν : Measure (Joint Θ r)) - β⁻¹ * (u ^ 2 / 2 * r * Real.log (1 + β ^ 2) + L ^ 2 / 2)) ≤
        perRow α ρ fun x => β * H x := by
      refine le_ciInf fun p => ?_
      have h3 := cost_test hH hβ p (Y (p.sched hβ)) (h _)
      have h4 : ∫ x, H x ∂(ν : Measure (Joint Θ r)) - β⁻¹ * (u ^ 2 / 2 * r * Real.log (1 + β ^ 2) + L ^ 2 / 2) ≤
          β⁻¹ * (u ^ 2 * p.A + value p.steps ρ fun x => β * H x) := by
        rw [sub_le_iff_le_add]; refine h3.trans (le_of_eq ?_); ring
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
end Projection.Law
#print axioms Projection.Law.cost_passes
