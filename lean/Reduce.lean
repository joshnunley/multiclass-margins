import Failure
import Survey
import Quiet
/-! Theorem 1, restricted fitting, for procedures that ask scalar questions. Failure needs a theorem of Zhang and Sun, stated
here as the hypothesis `Simulation`. -/
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing)
open Access.Exposure
variable {r : ℕ} (Δ : Simplex r)

/-- **Theorem 10 of Zhang and Sun (arXiv 2612.24697), for procedures that return frames.** Let `n + d ≤ C₀ N`, let `b`
be small and let `N` be large. A strategy with at most `b^(5/2) N²` scalar questions about a Gaussian matrix `X` can be
replaced by at most `2 k / (b^(3/2) N)` products with single vectors on a Gaussian matrix `G`, using independent coins. In a
coupling the outputs are the same and the operator norm of `X - G` is at most `C b^(1/8) √N`, except with probability
`exp (-c √b N)`. This is a hypothesis: it is not proved here. -/
def Simulation : Prop := ∀ C₀ : ℝ, 0 < C₀ → ∃ b₀ C c : ℝ, 0 < b₀ ∧ 0 < C ∧ 0 < c ∧ ∀ b : ℝ, 0 < b → b < b₀ → ∃ N₀ : ℕ, ∀ N n d r k : ℕ, N₀ ≤ N →
  (n : ℝ) + d ≤ C₀ * N → (k : ℝ) ≤ b ^ (5 / 2 : ℝ) * (N : ℝ) ^ 2 → ∀ S : Survey Unit n d r,
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsProbabilityMeasure ν) (m : ℕ) (P : Procedure Ω n d 1 r)
      (Γ : Measure (Matrix (Fin n) (Fin d) ℝ × (Ω × Matrix (Fin n) (Fin d) ℝ))),
      (m : ℝ) ≤ 2 * k / (b ^ (3 / 2 : ℝ) * N) ∧ Γ.map Prod.fst = gmat (Fin n) (Fin d) ∧ Γ.map Prod.snd = ν.prod (gmat (Fin n) (Fin d)) ∧
      (∀ᵐ x ∂Γ, S.output k () x.1 = P.output m x.2.1 x.2.2) ∧
      Γ {x | ¬ Band.Big (C * b ^ (1 / 8 : ℝ) * √N) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(c * √b * N)))

/-- The loss is Lipschitz in the projected rows. -/
theorem gap_near {n : ℕ} (hn : 0 < n) (t : ℝ) (l : Fin n → Fin (r + 1)) (Y Y' : Matrix (Fin n) (Fin r) ℝ) :
    √(meanGap Δ t l Y) ≤ √(meanGap Δ t l Y') + ‖Y - Y'‖ / √n := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have e (Z : Matrix (Fin n) (Fin r) ℝ) : √(meanGap Δ t l Z) = ‖(toLp 2 fun i => ‖Δ.push t (l i) (toLp 2 (Z i))‖ : EuclideanSpace ℝ (Fin n))‖ / √n := by
    rw [meanGap, Real.sqrt_mul (by positivity), Real.sqrt_inv, EuclideanSpace.norm_eq, inv_mul_eq_div]
    simp
  rw [e, e, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hs.le
  have h1 : ‖Y - Y'‖ = ‖(toLp 2 fun i => ‖(toLp 2 (Y i) : Ev r) - toLp 2 (Y' i)‖ : EuclideanSpace ℝ (Fin n))‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Band.norm_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [norm_norm]
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [h1]
  refine le_trans ?_ (norm_add_le _ _)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
  simp only [PiLp.add_apply, norm_norm]
  rw [Real.norm_of_nonneg (by positivity)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h2 := Δ.push_lip (t := t) (l := l i) (toLp 2 (Y i)) (toLp 2 (Y' i))
  have h3 := norm_le_norm_add_norm_sub' (Δ.push t (l i) (toLp 2 (Y i))) (Δ.push t (l i) (toLp 2 (Y' i)))
  linarith

/-- The loss of a fixed frame is stable under small changes of the data in operator norm. -/
theorem shortfall_near {n d : ℕ} (hn : 0 < n) (t : ℝ) (l : Fin n → Fin (r + 1)) {K : ℝ} (hK : 0 ≤ K) {X X' : Matrix (Fin n) (Fin d) ℝ} (h : Band.Big K (X - X'))
    {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) : shortfall Δ t l X U ≤ shortfall Δ t l X' U + K * √r / √n := by
  rw [shortfall_eq, shortfall_eq]
  refine (gap_near Δ hn t l (X * U) (X' * U)).trans (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)))
  rw [← Matrix.sub_mul]
  refine (h.mul_le hK U).trans (le_of_eq ?_)
  rw [Band.frame_norm hU]

section fix
variable {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}

/-- A survey with its seed fixed. -/
def Survey.fix (S : Survey Ω n d r) (ω : Ω) : Survey Unit n d r where
  ask j x := S.ask j (ω, x.2)
  frame x := S.frame (ω, x.2)
  ask_meas j := (S.ask_meas j).comp (measurable_const.prodMk measurable_snd)
  frame_meas := S.frame_meas.comp (measurable_const.prodMk measurable_snd)
  orth _ := S.orth _

theorem Survey.fix_output (S : Survey Ω n d r) (ω : Ω) (N : ℕ) (X : Matrix (Fin n) (Fin d) ℝ) : (S.fix ω).output N () X = S.output N ω X := by
  have h : tell (S.fix ω).ask () X N = tell S.ask ω X N := by
    induction N with
    | zero => rfl
    | succ N ih => rw [tell, tell, ih]; rfl
  change S.frame (ω, tell (S.fix ω).ask () X N) = _
  rw [h]; rfl

theorem survey_gap_meas (S : Survey Ω n d r) (N : ℕ) (t : ℝ) {ℓ : Ω → Fin n → Fin (r + 1)} (hℓ : Measurable ℓ) :
    Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => shortfall Δ t (ℓ x.1) x.2 (S.output N x.1 x.2) := by
  have h1 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => x.2 * S.output N x.1 x.2 := measurable_mmul measurable_snd (S.output_meas N)
  have h2 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (ℓ x.1, x.2 * S.output N x.1 x.2) := (hℓ.comp measurable_fst).prodMk h1
  have e : (fun x : Ω × Matrix (Fin n) (Fin d) ℝ => shortfall Δ t (ℓ x.1) x.2 (S.output N x.1 x.2)) =
      (fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => √(meanGap Δ t x.1 x.2)) ∘ fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (ℓ x.1, x.2 * S.output N x.1 x.2) := by
    funext x; exact shortfall_eq Δ t _ _ _
  rw [e]
  exact (meanGap_meas Δ t).sqrt.comp h2
end fix

/-- **Failure at every size, scalar questions.** Below the restricted threshold, a procedure that asks at most a small
proportion of `n d` scalar questions has a loss above a fixed level, except with exponentially small probability or when
the labels are out of balance. -/
theorem surveys_floor (hZS : Simulation) (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 < u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d k : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ κ → (k : ℝ) ≤ κ * (n * d) →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Survey Ω n d r) (ℓ : Ω → Fin n → Fin (r + 1)), Measurable ℓ →
        (μ.prod (gmat (Fin n) (Fin d))) {x | shortfall Δ t (ℓ x.1) x.2 (S.output k x.1 x.2) ≤ ε} ≤
          ENNReal.ofReal (Real.exp (-(κ * d))) + ENNReal.ofReal (Real.exp (-(κ * d))) + μ {ω | ∃ a, κ < |share (ℓ ω) a - ((r:ℝ) + 1)⁻¹|} := by
  obtain ⟨ε, hε, κ, hκ, D₀, hP⟩ := products_floor Δ hr Z hu.le hd
  obtain ⟨b₀, C, c, hb₀, hC, hc, hZ⟩ := hZS (4 / u ^ 2 + 1) (by positivity)
  obtain ⟨β, hβ⟩ : ∃ β, β = ε / (2 * C * (u + 1) * (√r + 1)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = min (b₀ / 2) (β ^ 8) := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b < b₀ := by rw [hb]; exact (min_le_left _ _).trans_lt (by linarith)
  have hb2 : b ^ (1 / 8 : ℝ) ≤ β := by
    have h1 : b ≤ β ^ 8 := by rw [hb]; exact min_le_right _ _
    refine (Real.rpow_le_rpow hb0.le h1 (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; norm_num
  obtain ⟨N₀, hN₀⟩ := hZ b hb0 hb1
  have p1 : 0 < b ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have p2 : 0 < b ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have p3 : 0 < √b := Real.sqrt_pos.2 hb0
  obtain ⟨κ', hκ'⟩ : ∃ κ', κ' = min (min (min κ (c * √b)) (min (u / 2) 1)) (min (b ^ (5 / 2 : ℝ) * u ^ 2 / 4) (κ * b ^ (3 / 2 : ℝ) * u ^ 2 / 32)) := ⟨_, rfl⟩
  have q0 : 0 < κ' := by rw [hκ']; positivity
  have q1 : κ' ≤ κ := by rw [hκ']; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have q2 : κ' ≤ c * √b := by rw [hκ']; exact ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have q3 : κ' ≤ u / 2 := by rw [hκ']; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have q4 : κ' ≤ 1 := by rw [hκ']; exact ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have q5 : κ' ≤ b ^ (5 / 2 : ℝ) * u ^ 2 / 4 := by rw [hκ']; exact (min_le_right _ _).trans (min_le_left _ _)
  have q6 : κ' ≤ κ * b ^ (3 / 2 : ℝ) * u ^ 2 / 32 := by rw [hκ']; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε / 2, by positivity, κ', q0, max (max D₀ N₀) (max 1 ⌈4 / κ⌉₊), fun n d k hn hdD hdu hk Ω _ μ _ S ℓ hℓ => ?_⟩
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have d1 : D₀ ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hdD
  have d2 : N₀ ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hdD
  have d3 : 1 ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hdD
  have d4 : 4 / κ ≤ d := Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hdD)
  have hd' : (0:ℝ) < d := by exact_mod_cast d3
  -- the two dimensions are comparable
  have s0 : 0 < √(n:ℝ) := Real.sqrt_pos.2 hn'
  have s1 : u / 2 ≤ √(d / n : ℝ) := by have := (abs_le.1 hdu).1; linarith
  have s2 : √(d / n : ℝ) ≤ u + 1 := by have := (abs_le.1 hdu).2; linarith
  have hnd : (n:ℝ) ≤ 4 / u ^ 2 * d := by
    have h1 := pow_le_pow_left₀ (by positivity) s1 2
    rw [Real.sq_sqrt (by positivity), le_div_iff₀ hn'] at h1
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have hk1 : (k:ℝ) ≤ κ' * (4 / u ^ 2) * (d:ℝ) ^ 2 := by
    refine hk.trans ?_
    calc κ' * (n * d) ≤ κ' * (4 / u ^ 2 * d * d) := by gcongr
      _ = _ := by ring
  have hk2 : (k:ℝ) ≤ b ^ (5 / 2 : ℝ) * (d:ℝ) ^ 2 := by
    refine hk1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    calc κ' * (4 / u ^ 2) ≤ b ^ (5 / 2 : ℝ) * u ^ 2 / 4 * (4 / u ^ 2) := by gcongr
      _ = _ := by field_simp
  have hE : MeasurableSet {x : Ω × Matrix (Fin n) (Fin d) ℝ | shortfall Δ t (ℓ x.1) x.2 (S.output k x.1 x.2) ≤ ε / 2} :=
    measurableSet_le (survey_gap_meas Δ S k t hℓ) measurable_const
  let B₀ : Set (Fin n → Fin (r + 1)) := {l | ∃ a, κ' < |share l a - ((r:ℝ) + 1)⁻¹|}
  have hB : MeasurableSet (ℓ ⁻¹' B₀) := hℓ B₀.toFinite.measurableSet
  have hslice (ω : Ω) : gmat (Fin n) (Fin d) {X | shortfall Δ t (ℓ ω) X (S.output k ω X) ≤ ε / 2} ≤
      ENNReal.ofReal (Real.exp (-(κ' * d))) + ENNReal.ofReal (Real.exp (-(κ' * d))) + (ℓ ⁻¹' B₀).indicator 1 ω := by
    by_cases hω : ω ∈ ℓ ⁻¹' B₀
    · rw [Set.indicator_of_mem hω]
      exact prob_le_one.trans le_add_self
    rw [Set.indicator_of_notMem hω, add_zero]
    obtain ⟨Ω', mΩ, ν, hν, m, P, Γ, g1, g2, g3, g4, g5⟩ := hN₀ d n d r k d2 (by linarith) hk2 (S.fix ω)
    have hm : ((m:ℝ) + 1) * ((1:ℕ) + 1) ≤ κ * d := by
      have h1 : (m:ℝ) ≤ κ / 4 * d := by
        refine g1.trans ?_
        rw [div_le_iff₀ (by positivity)]
        calc 2 * (k:ℝ) ≤ 2 * (κ * b ^ (3 / 2 : ℝ) * u ^ 2 / 32 * (4 / u ^ 2) * (d:ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left (hk1.trans ?_) (by norm_num)
              gcongr
          _ = κ / 4 * d * (b ^ (3 / 2 : ℝ) * d) := by field_simp; ring
      rw [div_le_iff₀ hκ] at d4
      push_cast
      linarith
    have h2 := hP n d 1 m hn d1 (hdu.trans q1) hm Ω' ν P (fun _ => ℓ ω) measurable_const
    have h3 : ν {_ω' : Ω' | ∃ a, κ < |share (ℓ ω) a - ((r:ℝ) + 1)⁻¹|} = 0 := by
      have e : {_ω' : Ω' | ∃ a, κ < |share (ℓ ω) a - ((r:ℝ) + 1)⁻¹|} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun x hx => hω ?_
        obtain ⟨a, ha⟩ := hx
        exact ⟨a, q1.trans_lt ha⟩
      rw [e, measure_empty]
    rw [h3, add_zero] at h2
    have hA : MeasurableSet {X | shortfall Δ t (ℓ ω) X (S.output k ω X) ≤ ε / 2} := measurable_prodMk_left hE
    have h4 : gmat (Fin n) (Fin d) {X | shortfall Δ t (ℓ ω) X (S.output k ω X) ≤ ε / 2} = Γ (Prod.fst ⁻¹' {X | shortfall Δ t (ℓ ω) X (S.output k ω X) ≤ ε / 2}) := by
      have h7 := Measure.map_apply (μ := Γ) measurable_fst hA
      rw [g2] at h7; exact h7
    rw [h4]
    have h5 : Γ (Prod.snd ⁻¹' {x | shortfall Δ t (ℓ ω) x.2 (P.output m x.1 x.2) ≤ ε}) ≤ ENNReal.ofReal (Real.exp (-(κ' * d))) := by
      refine (Measure.le_map_apply measurable_snd.aemeasurable _).trans ?_
      rw [g3]
      refine h2.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      gcongr
    have h6 : Γ {x | ¬ Band.Big (C * b ^ (1 / 8 : ℝ) * √d) (x.1 - x.2.2)} ≤ ENNReal.ofReal (Real.exp (-(κ' * d))) := by
      refine g5.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
      gcongr
    refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add h5 h6))
    refine measure_mono_ae ?_
    filter_upwards [g4] with x hx hx1
    by_contra hno
    obtain ⟨f1, f2⟩ := not_or.1 hno
    have f2 : Band.Big (C * b ^ (1 / 8 : ℝ) * √d) (x.1 - x.2.2) := not_not.1 f2
    refine f1 ?_
    change shortfall Δ t (ℓ ω) x.2.2 (P.output m x.2.1 x.2.2) ≤ ε
    have hx1 : shortfall Δ t (ℓ ω) x.1 (S.output k ω x.1) ≤ ε / 2 := hx1
    rw [S.fix_output] at hx
    rw [hx] at hx1
    have f3 : Band.Big (C * b ^ (1 / 8 : ℝ) * √d) (x.2.2 - x.1) := by
      have e : x.2.2 - x.1 = -(x.1 - x.2.2) := (neg_sub _ _).symm
      rw [e]
      refine ⟨fun y => ?_, fun y => ?_⟩
      · have := f2.fwd y; rwa [Matrix.neg_mulVec, Band.nm_neg]
      · have := f2.bwd y; rwa [Matrix.transpose_neg, Matrix.neg_mulVec, Band.nm_neg]
    have f4 := shortfall_near Δ hn t (ℓ ω) (by positivity) f3 (P.orth (x.2.1, P.replies x.2.1 x.2.2 m))
    have f5 : C * b ^ (1 / 8 : ℝ) * √d * √r / √n ≤ ε / 2 := by
      calc C * b ^ (1 / 8 : ℝ) * √d * √r / √n = C * b ^ (1 / 8 : ℝ) * √(d / n) * √r := by
            rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
        _ ≤ C * β * (u + 1) * (√r + 1) := by gcongr; linarith
        _ = ε / 2 := by rw [hβ]; field_simp
    exact f4.trans ((add_le_add hx1 f5).trans (by linarith))
  rw [Measure.prod_apply hE]
  refine (lintegral_mono hslice).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one hB]
  rfl

/-- **Theorem 1, restricted fitting, failure, for scalar questions.** Let `d / n → u²` with `u²` below the restricted
threshold. There is one level `ε > 0` such that every sequence of procedures that asks `o(n d)` scalar questions has a
loss above `ε` with probability tending to one. This assumes the theorem of Zhang and Sun. -/
theorem surveys_miss (hZS : Simulation) (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ {N : ℕ → ℕ}, Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) →
      ∀ (Ω : ℕ → Type*) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
        (S : ∀ k, Survey (Ω k) (n k) (d k) r) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)), (∀ k, Measurable (ℓ k)) →
        (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | shortfall Δ t (ℓ k x.1) x.2 ((S k).output (N k) x.1 x.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, κ, hκ, D₀, hP⟩ := surveys_floor Δ hZS hr Z hu h
  refine ⟨ε, hε, fun {n d} hg {N} hN Ω _ μ _ S ℓ hℓ hlaw => ?_⟩
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (max 1 ((|u| + 1) ^ 2) * (N:ℝ))
    filter_upwards [hg.eventually one_pos M] with k hk
    exact Access.Plan.rows_grow (hg.pos k) hk.2 (hM.trans (by exact_mod_cast hk.1))
  have h1 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(κ * d k)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => Real.exp (-(κ * d k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp hg.large).const_mul_atTop hκ)
    simpa using ENNReal.tendsto_ofReal h2
  have h2 := (h1.add h1).add ((share_prob (r := r) hκ).comp hn)
  simp only [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hg.eventually hκ (max D₀ 1), hN.eventually_le_const hκ] with k hk hk2
  have hd0 : (0:ℝ) < d k := by exact_mod_cast (le_max_right D₀ 1).trans hk.1
  have hn0 : (0:ℝ) < n k := by exact_mod_cast hg.pos k
  have h3 := hP (n k) (d k) (N k) (hg.pos k) ((le_max_left _ _).trans hk.1) hk.2 ((div_le_iff₀ (by positivity)).1 hk2) (Ω k) (μ k) (S k) (ℓ k) (hℓ k)
  refine h3.trans (add_le_add le_rfl (le_of_eq ?_))
  have hB : MeasurableSet {l : Fin (n k) → Fin (r + 1) | ∃ a, κ < |share l a - ((r:ℝ) + 1)⁻¹|} := (Set.toFinite _).measurableSet
  change _ = (Measure.pi fun _ : Fin (n k) => die r) _
  rw [← hlaw k, Measure.map_apply (hℓ k) hB]; rfl
end Multi
#print axioms Multi.surveys_floor
#print axioms Multi.surveys_miss
