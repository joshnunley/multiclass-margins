import Steady
/-! Below the threshold there are displacements on the inputs of the prediction problem whose
outputs almost meet the margin and have uniformly small energy far from the origin. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Input inputs Schedule Delayed)

theorem bound_split {X : Type*} [MeasurableSpace X] {ρ : Measure X} {F G H : X → ℝ} (hG : Measurable G) (hG0 : ∀ x, 0 ≤ G x) (hH0 : ∀ x, 0 ≤ H x)
    (h : ∀ x, F x ≤ 2 * G x + 2 * H x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : ∫⁻ x, ENNReal.ofReal (G x) ∂ρ ≤ ENNReal.ofReal a)
    (h2 : ∫⁻ x, ENNReal.ofReal (H x) ∂ρ ≤ ENNReal.ofReal b) : ∫⁻ x, ENNReal.ofReal (F x) ∂ρ ≤ ENNReal.ofReal (2 * a + 2 * b) := by
  calc ∫⁻ x, ENNReal.ofReal (F x) ∂ρ ≤ ∫⁻ x, (2 * ENNReal.ofReal (G x) + 2 * ENNReal.ofReal (H x)) ∂ρ := by
        refine lintegral_mono fun x => (ENNReal.ofReal_le_ofReal (h x)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by linarith [hG0 x]) (by linarith [hH0 x]), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ 2 * ENNReal.ofReal a + 2 * ENNReal.ofReal b := by
        rw [lintegral_add_left (hG.ennreal_ofReal.const_mul 2), lintegral_const_mul _ hG.ennreal_ofReal, lintegral_const_mul' _ _ (by simp)]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]

variable {r : ℕ} (Δ : Simplex r)

/-- The squared length beyond a radius, for vectors of the Euclidean space. -/
def far2 (R : ℝ) (x : Ev r) : ℝ := Band.beyond R (ofLp x)

theorem far2_nonneg (R : ℝ) (x : Ev r) : 0 ≤ far2 R x := Band.beyond_nonneg R _

theorem far2_meas (R : ℝ) : Measurable (far2 R : Ev r → ℝ) := (Band.measurable_beyond R).comp (PiLp.continuous_ofLp 2 _).measurable

theorem sq_dot (x : Ev r) : ofLp x ⬝ᵥ ofLp x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]

theorem far2_le (R : ℝ) (x y : Ev r) : far2 R x ≤ 2 * far2 R y + 2 * ‖x - y‖ ^ 2 := by
  have h := Band.beyond_le R (ofLp x) (ofLp y)
  rwa [← WithLp.ofLp_sub, sq_dot] at h

theorem far2_radius {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → Ev r} (hV : MemLp V 2 μ) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫⁻ ω, ENNReal.ofReal (far2 R (V ω)) ∂μ ≤ ENNReal.ofReal c := by
  have ho : Measurable fun x : Ev r => ofLp x := (PiLp.continuous_ofLp 2 _).measurable
  have hm : AEMeasurable (fun ω => ofLp (V ω)) μ := ho.comp_aemeasurable hV.1.aemeasurable
  have h1 : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂(μ.map fun ω => ofLp (V ω)) ≠ ⊤ := by
    rw [lintegral_map' Band.measurable_len.ennreal_ofReal.aemeasurable hm]
    simp_rw [sq_dot]
    rw [← ofReal_integral_eq_lintegral_ofReal hV.norm.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  obtain ⟨R, hR, h2⟩ := Band.exists_radius h1 hc
  rw [lintegral_map' (Band.measurable_beyond R).ennreal_ofReal.aemeasurable hm] at h2
  exact ⟨R, hR, h2⟩

/-- **Below the threshold the published prediction problem has displacements whose outputs almost meet the
margin, with uniformly small energy far from the origin.** -/
theorem core (hr : 0 < r) (Z : Paths r) {u t₀ : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t₀ < u ^ 2) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ (m : ℕ) (S : ℕ → Mt r) (E : Input r (m + 1) → Fin r → ℝ), Schedule (m + 1) S ∧ Delayed (m + 1) S (1 - S 1) E ∧
      ∫⁻ p, ENNReal.ofReal (‖Δ.push t₀ (tint p.1) (toLp 2 (∑ j, p.2 j + u • E p))‖ ^ 2) ∂(inputs (m + 1) S) ≤ ENNReal.ofReal ε ∧
      ∫⁻ p, ENNReal.ofReal (Band.beyond R (∑ j, p.2 j + u • E p)) ∂(inputs (m + 1) S) ≤ ENNReal.ofReal c := by
  obtain ⟨t, ht, ht1⟩ : ∃ t, t₀ < t ∧ deltaRes Δ hr Z t < u ^ 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] t₀, deltaRes Δ hr Z t < u ^ 2 :=
      nhdsWithin_le_nhds ((deltaRes_curve Δ hr Z).1.continuousAt.eventually (gt_mem_nhds h))
    obtain ⟨t, a, b⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, b, a⟩
  obtain ⟨C, hC⟩ := res_balanced Δ hr Z ht1
  let Y := Z.flow C
  obtain ⟨D, D₀, hD, hDm, hD0, hlim⟩ := steady Δ Y (t := t) (v := u ^ 2) hC
  have hB : MemLp (Y.B 1) 2 (Z.μ C) := B_L Y
  have hV0 : MemLp (fun ω => Y.B 1 ω + D₀ ω) 2 (Z.μ C) := hB.add hD0
  obtain ⟨R, hR, hR1⟩ := far2_radius hV0 (show 0 < c / 16 by positivity)
  refine ⟨R, hR, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = ∫ ω, ‖Y.B 1 ω + D₀ ω‖ ^ 2 ∂(Z.μ C) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; exact integral_nonneg fun ω => sq_nonneg _
  obtain ⟨σ, hσ, hσ1, h2, h3, h3'⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ t₀ ≤ σ * t ∧ (1 - σ ^ 2) * r ≤ min ε (c / 16) ∧ (1 - σ) ^ 2 * (2 * M + 2 * 1) ≤ c / 16 := by
    have c1 : Continuous fun σ : ℝ => σ * t := by fun_prop
    have c2 : Continuous fun σ : ℝ => (1 - σ ^ 2) * (r:ℝ) := by fun_prop
    have c3 : Continuous fun σ : ℝ => (1 - σ) ^ 2 * (2 * M + 2 * 1) := by fun_prop
    have h1 : ∀ᶠ σ in 𝓝[<] (1:ℝ), t₀ < σ * t := nhdsWithin_le_nhds (c1.continuousAt.eventually (lt_mem_nhds (by simpa using ht)))
    have h2 : ∀ᶠ σ in 𝓝[<] (1:ℝ), (1 - σ ^ 2) * (r:ℝ) < min ε (c / 16) :=
      nhdsWithin_le_nhds (c2.continuousAt.eventually (gt_mem_nhds (by simpa using ⟨hε, by positivity⟩)))
    have h2' : ∀ᶠ σ in 𝓝[<] (1:ℝ), (1 - σ) ^ 2 * (2 * M + 2 * 1) < c / 16 := nhdsWithin_le_nhds (c3.continuousAt.eventually (gt_mem_nhds (by simpa using hc)))
    have h3 : ∀ᶠ σ in 𝓝[<] (1:ℝ), 0 < σ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    obtain ⟨σ, ⟨⟨⟨a, b⟩, b'⟩, c⟩, d⟩ := ((((h1.and h2).and h2').and h3).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, d, a.le, b.le, b'.le⟩
  have hs : σ ^ 2 < 1 := by nlinarith
  have hs' : 0 < (1 - σ ^ 2) / 2 := by linarith
  obtain ⟨N, hN, hmesh⟩ := clock_small C.1 (show 0 < (1 - σ ^ 2) / 2 / (r ^ 2 + 1) by positivity)
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (show 0 < u ^ 2 * ((1 - σ ^ 2) / 2) by positivity))).and
    (hlim.eventually (ge_mem_nhds (show 0 < min 1 (c / 16) by positivity)))).and (eventually_ge_atTop N)).exists
  obtain ⟨g1, g2, g3⟩ := hD n
  obtain ⟨E, hE, hE1, V, hVm, hVl, hVd⟩ := discrete Δ Y C.2 (v := u ^ 2) hu le_rfl hσ hs.le
    ((mul_le_of_le_one_left (by positivity) hs.le).trans hn1) h2 hN
    (fun k hk => below_small (C.1.mono _ _ (frac_mem hN hk.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN hk).2) (hmesh N le_rfl k hk) hs'.le) g1 g2 (g3 N hN hn3)
  refine ⟨N + 1, shrunk C.1 σ N, E, shrunk_schedule C.2 hN hs.le, hE, hE1.trans (ENNReal.ofReal_le_ofReal (h3.trans (min_le_left _ _))), ?_⟩
  -- the energy far from the origin
  have hdm : ∫⁻ ω, ENNReal.ofReal (‖D n ω - D₀ ω‖ ^ 2) ∂(Z.μ C) ≤ ENNReal.ofReal (min 1 (c / 16)) := by
    have h4 := ofReal_integral_eq_lintegral_ofReal (g1.2.1.sub hD0).norm.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)
    exact (le_of_eq h4.symm).trans (ENNReal.ofReal_le_ofReal hn2)
  have hBm : Measurable (Y.B 1) := (Y.adapted 1 zero_le_one le_rfl).mono (Y.F.le _) le_rfl
  have hV0m : Measurable fun ω => Y.B 1 ω + D₀ ω := hBm.add hDm
  have hVn : Measurable fun ω => Y.B 1 ω + D n ω := hBm.add (g1.1.mono (Y.F.le _) le_rfl)
  have e (ω) : ‖(Y.B 1 ω + D n ω) - (Y.B 1 ω + D₀ ω)‖ ^ 2 = ‖D n ω - D₀ ω‖ ^ 2 := by rw [add_sub_add_left_eq_sub]
  have hsq (x y : Ev r) : ‖x‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * ‖x - y‖ ^ 2 := by
    have h1 : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by have := norm_add_le y (x - y); rwa [add_sub_cancel] at this
    nlinarith [pow_le_pow_left₀ (norm_nonneg x) h1 2, sq_nonneg (‖y‖ - ‖x - y‖)]
  have hnm : Measurable fun x : Ev r => ‖x‖ ^ 2 := (continuous_norm.pow 2).measurable
  have b1 : ∫⁻ ω, ENNReal.ofReal (far2 R (Y.B 1 ω + D n ω)) ∂(Z.μ C) ≤ ENNReal.ofReal (2 * (c / 16) + 2 * (c / 16)) := by
    refine bound_split (G := fun ω => far2 R (Y.B 1 ω + D₀ ω)) (H := fun ω => ‖D n ω - D₀ ω‖ ^ 2) ((far2_meas R).comp hV0m) (fun ω => far2_nonneg R _)
      (fun ω => sq_nonneg _) (fun ω => ?_) (by positivity) (by positivity) hR1 (hdm.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
    rw [← e]; exact far2_le R _ _
  have b2 : ∫⁻ ω, ENNReal.ofReal (‖Y.B 1 ω + D n ω‖ ^ 2) ∂(Z.μ C) ≤ ENNReal.ofReal (2 * M + 2 * 1) := by
    refine bound_split (G := fun ω => ‖Y.B 1 ω + D₀ ω‖ ^ 2) (H := fun ω => ‖D n ω - D₀ ω‖ ^ 2) (hnm.comp hV0m) (fun ω => sq_nonneg _)
      (fun ω => sq_nonneg _) (fun ω => ?_) hM0 zero_le_one ?_ (hdm.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    · rw [← e]; exact hsq _ _
    · rw [hM, ← ofReal_integral_eq_lintegral_ofReal hV0.norm.integrable_sq (Eventually.of_forall fun ω => sq_nonneg _)]
  have hcop {F : Ev r → ℝ} (hF : Measurable F) : ∫⁻ p, ENNReal.ofReal (F (V p)) ∂(inputs (N + 2) (shrunk C.1 σ N)) = ∫⁻ ω, ENNReal.ofReal (F (Y.B 1 ω + D n ω)) ∂(Z.μ C) := by
    rw [← lintegral_map (f := fun x => ENNReal.ofReal (F x)) hF.ennreal_ofReal hVm, hVl, lintegral_map hF.ennreal_ofReal hVn]
  rw [← hcop (far2_meas R)] at b1
  rw [← hcop hnm] at b2
  have b3 : ∫⁻ p, ENNReal.ofReal ((1 - σ) ^ 2 * ‖V p‖ ^ 2) ∂(inputs (N + 2) (shrunk C.1 σ N)) ≤ ENNReal.ofReal (c / 16) := by
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h3')
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg (1 - σ))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul_right b2 _
  let O (p : Input r (N + 2)) : Ev r := toLp 2 (∑ j, p.2 j + u • E p)
  have b4 : ∫⁻ p, ENNReal.ofReal (‖O p - V p‖ ^ 2) ∂(inputs (N + 2) (shrunk C.1 σ N)) ≤ ENNReal.ofReal (2 * (c / 16) + 2 * (c / 16)) := by
    refine bound_split (G := fun p => (1 - σ) ^ 2 * ‖V p‖ ^ 2) (H := fun p => ‖O p - σ • V p‖ ^ 2) ((hnm.comp hVm).const_mul _) (fun p => by positivity)
      (fun p => sq_nonneg _) (fun p => ?_) (by positivity) (by positivity) b3 (hVd.trans (ENNReal.ofReal_le_ofReal (h3.trans (min_le_right _ _))))
    have h4 := hsq (O p - V p) (-((1 - σ) • V p))
    have h5 : O p - V p - -((1 - σ) • V p) = O p - σ • V p := by module
    rwa [norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h5] at h4
  refine (bound_split (F := fun p => far2 R (O p)) (G := fun p => far2 R (V p)) (H := fun p => ‖O p - V p‖ ^ 2) ((far2_meas R).comp hVm) (fun p => far2_nonneg R _)
      (fun p => sq_nonneg _) (fun p => far2_le R _ _) (by positivity) (by positivity) b1 b4).trans (ENNReal.ofReal_le_ofReal (by linarith))
end Multi
#print axioms Multi.core
