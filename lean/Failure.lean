import Preface
import Choose
import Access.Theorems
import Tinted
/-! Theorem 1, restricted fitting, failure: when the ratio of columns to rows is below the
restricted threshold, no procedure with few products brings the loss close to zero. -/
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing)
open Access.Exposure
variable {r : ℕ} (Δ : Simplex r)

/-- The mean square distance of labelled rows to their cones. -/
def meanGap {n : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (Y : Matrix (Fin n) (Fin r) ℝ) : ℝ := (n:ℝ)⁻¹ * ∑ i, ‖Δ.push t (l i) (toLp 2 (Y i))‖ ^ 2

theorem meanGap_meas {n : ℕ} (t : ℝ) : Measurable fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => meanGap Δ t x.1 x.2 := by
  refine measurable_from_prod_countable_right (f := fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => meanGap Δ t x.1 x.2) fun l => ?_
  refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
  exact ((Δ.push_cont.measurable.comp (toLp_meas.comp (measurable_pi_apply i))).norm).pow_const 2

theorem shortfall_eq {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    shortfall Δ t l X U = √(meanGap Δ t l (X * U)) := by
  have e (i : Fin n) : (X * U) i = Uᵀ *ᵥ X i := by
    funext j
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  simp only [shortfall, meanGap, push_dist, e]

/-- The share of a label. -/
def share {n : ℕ} (l : Fin n → Fin (r + 1)) (a : Fin (r + 1)) : ℝ := (n:ℝ)⁻¹ * ∑ i, if l i = a then (1:ℝ) else 0

section Size
variable {Ω : Type*} [MeasurableSpace Ω] {n d w : ℕ} (P : Procedure Ω n d w r) {ℓ : Ω → Fin n → Fin (r + 1)} (hℓ : Measurable ℓ) (m : ℕ)

theorem preface_total : (((preface P hℓ).total (m + 1) : ℕ) : ℝ) ≤ 2 * (3 * r + 2) * ((m + 1) * (w + 1)) := by
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have hw0 : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (((preface P hℓ).total (m + 1) : ℕ) : ℝ) = (m + 1 + 1) * (2 * (w + (r + 1)) + r) := by
    simp [Procedure.total, Procedure.width]
  have h3 : (2 * (w + (r + 1)) + r : ℝ) ≤ (3 * r + 2) * (w + 1) := by nlinarith [mul_nonneg hr0 hw0]
  rw [h2]
  calc ((m : ℝ) + 1 + 1) * (2 * (w + (r + 1)) + r) ≤ (2 * (m + 1)) * ((3 * r + 2) * (w + 1)) :=
        mul_le_mul (by linarith) h3 (by positivity) (by positivity)
    _ = _ := by ring

theorem preface_opening : opening (preface P hℓ) ≤ (preface P hℓ).total (m + 1) := by
  have h2 : (preface P hℓ).total (m + 1) = (m + 1) * (preface P hℓ).width + (preface P hℓ).width := by unfold Procedure.total; ring
  have h3 : (preface P hℓ).width ≤ (m + 1) * (preface P hℓ).width := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)
  have h4 : opening (preface P hℓ) = (preface P hℓ).width + (w + (r + 1)) := rfl
  have h5 : (preface P hℓ).width = 2 * (w + (r + 1)) + r := rfl
  omega

theorem gap_run_meas (t : ℝ) (hℓ : Measurable ℓ) : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2) := by
  have h1 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => x.2 * P.output m x.1 x.2 := measurable_mmul measurable_snd (P.measurable_output m measurable_fst measurable_snd)
  have h2 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (ℓ x.1, x.2 * P.output m x.1 x.2) := (hℓ.comp measurable_fst).prodMk h1
  have e : (fun x : Ω × Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2)) =
      (fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => meanGap Δ t x.1 x.2) ∘ fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (ℓ x.1, x.2 * P.output m x.1 x.2) := rfl
  rw [e]
  exact (meanGap_meas Δ t).comp h2

/-- For balanced labels, a small loss needs a bad transcript. -/
theorem slice_floor {t τ ε : ℝ} (ω : Ω)
    (h : ∀ ξ, Good ((preface P hℓ).machine (m + 1) ω) ((preface P hℓ).total (m + 1)) τ ξ →
      ε < meanGap Δ t (ℓ ω) ((sim ((preface P hℓ).machine (m + 1) ω) ξ ((preface P hℓ).total (m + 1))).2.2 *
        (preface P hℓ).output (m + 1) ω (sim ((preface P hℓ).machine (m + 1) ω) ξ ((preface P hℓ).total (m + 1))).2.2)) :
    gmat (Fin n) (Fin d) {X | meanGap Δ t (ℓ ω) (X * P.output m ω X) ≤ ε} ≤
      noise (Fin n) (Fin d) {ξ | ¬Good ((preface P hℓ).machine (m + 1) ω) ((preface P hℓ).total (m + 1)) τ ξ} := by
  have hE : MeasurableSet {X : Matrix (Fin n) (Fin d) ℝ | meanGap Δ t (ℓ ω) (X * P.output m ω X) ≤ ε} := by
    have h1 : Measurable fun X : Matrix (Fin n) (Fin d) ℝ => (ω, X) := measurable_prodMk_left
    have e : (fun X : Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ ω) (X * P.output m ω X)) =
      (fun x : Ω × Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2)) ∘ fun X => (ω, X) := rfl
    have h2 : Measurable fun X : Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ ω) (X * P.output m ω X) := by
      rw [e]; exact (gap_run_meas Δ P m t hℓ).comp h1
    exact measurableSet_le h2 measurable_const
  refine run_event (preface P hℓ) (m + 1) ω hE fun ξ X hG => ?_
  have h2 := h ξ hG
  rw [← (preface P hℓ).output_fill (m + 1) ω ξ X, preface_output P hℓ] at h2
  exact not_le.2 h2
end Size

/-- **Failure at every size.** Below the restricted threshold, a procedure whose products have few columns in total
compared with the number of columns of the data has a loss above a fixed level, except with exponentially small
probability or when the labels are out of balance. The seed carries the labels and may carry anything else that is
independent of the data. -/
theorem products_floor (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu0 : 0 ≤ u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d w m : ℕ, 0 < n → D₀ ≤ d → |√(d / n) - u| ≤ κ → ((m : ℝ) + 1) * (w + 1) ≤ κ * d →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Procedure Ω n d w r) (ℓ : Ω → Fin n → Fin (r + 1)), Measurable ℓ →
        (μ.prod (gmat (Fin n) (Fin d))) {x | shortfall Δ t (ℓ x.1) x.2 (P.output m x.1 x.2) ≤ ε} ≤
          ENNReal.ofReal (Real.exp (-(κ * d))) + μ {ω | ∃ a, κ < |share (ℓ ω) a - ((r:ℝ) + 1)⁻¹|} := by
  obtain ⟨τ, h0, h1, ε, hε, hfloor⟩ := loss_floor Δ hr Z hu0 hd
  obtain ⟨κ₀, k0, D, hgood⟩ := good_event h0 (by linarith) (le_max_left 1 ((|u| + 1) ^ 2))
  refine ⟨√ε, Real.sqrt_pos.2 hε, min τ (κ₀ / (2 * (3 * r + 2))), by positivity, D, fun n d w m hn hdD hu hw Ω _ μ _ P ℓ hℓ => ?_⟩
  generalize hκ : min τ (κ₀ / (2 * (3 * r + 2))) = κ at *
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have e1 : κ ≤ τ := by rw [← hκ]; exact min_le_left _ _
  have e2 : κ * (2 * (3 * r + 2)) ≤ κ₀ := by
    rw [← le_div_iff₀ (by positivity), ← hκ]; exact min_le_right _ _
  have e0 : 0 < κ := by rw [← hκ]; positivity
  have e3 : κ ≤ κ₀ := by nlinarith
  have hN : (((preface P hℓ).total (m + 1) : ℕ) : ℝ) ≤ κ₀ * d := by
    refine (preface_total P hℓ m).trans ?_
    calc 2 * (3 * (r:ℝ) + 2) * ((m + 1) * (w + 1)) ≤ 2 * (3 * r + 2) * (κ * d) := by gcongr
      _ = κ * (2 * (3 * r + 2)) * d := by ring
      _ ≤ _ := by gcongr
  have hset : {x : Ω × Matrix (Fin n) (Fin d) ℝ | shortfall Δ t (ℓ x.1) x.2 (P.output m x.1 x.2) ≤ √ε} =
      {x | meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2) ≤ ε} := by
    ext x
    change shortfall Δ t (ℓ x.1) x.2 (P.output m x.1 x.2) ≤ √ε ↔ meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2) ≤ ε
    rw [shortfall_eq]
    exact Real.sqrt_le_sqrt_iff hε.le
  have hE : MeasurableSet {x : Ω × Matrix (Fin n) (Fin d) ℝ | meanGap Δ t (ℓ x.1) (x.2 * P.output m x.1 x.2) ≤ ε} :=
    measurableSet_le (gap_run_meas Δ P m t hℓ) measurable_const
  let B₀ : Set (Fin n → Fin (r + 1)) := {l | ∃ a, κ < |share l a - ((r:ℝ) + 1)⁻¹|}
  have hB : MeasurableSet (ℓ ⁻¹' B₀) := hℓ B₀.toFinite.measurableSet
  have hslice (ω : Ω) : gmat (Fin n) (Fin d) {X | meanGap Δ t (ℓ ω) (X * P.output m ω X) ≤ ε} ≤
      ENNReal.ofReal (Real.exp (-(κ * d))) + (ℓ ⁻¹' B₀).indicator 1 ω := by
    by_cases hω : ω ∈ ℓ ⁻¹' B₀
    · rw [Set.indicator_of_mem hω]
      exact prob_le_one.trans le_add_self
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hfreq : ∀ a, |share (ℓ ω) a - ((r:ℝ) + 1)⁻¹| ≤ τ := fun a => (not_lt.1 fun h => hω ⟨a, h⟩).trans e1
      refine (slice_floor Δ P hℓ m (τ := τ) ω fun ξ hG => ?_).trans
        ((hgood n d _ hdD (Access.ratio_bound hn (by linarith) hu) hN _).trans
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (by gcongr)))))
      exact hfloor n d _ _ ξ ((preface P hℓ).coeff (m + 1) ω ξ) _ (ℓ ω) (opening (preface P hℓ)) hn hG (hu.trans e1)
        ((preface P hℓ).coeff_gram (m + 1) ω ξ) (fun k _ => (preface P hℓ).coeff_unit (m + 1) ω ξ k) ((preface P hℓ).output_rows (m + 1) ω ξ)
        (preface_known P hℓ m ω) (preface_opening P hℓ m) (preface_span P hℓ m ω ξ) hfreq
  rw [hset, Measure.prod_apply hE]
  refine (lintegral_mono hslice).trans (le_of_eq ?_)
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one hB]
  rfl

/-- The shares of independent uniform labels converge. -/
theorem share_prob {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => die r) {l | ∃ a, κ < |share l a - ((r:ℝ) + 1)⁻¹|}) atTop (𝓝 0) := by
  have h1 (a : Fin (r + 1)) : Tendsto (fun n : ℕ => (Measure.pi fun _ : Fin n => die r) {l | κ ≤ |share l a - ((r:ℝ) + 1)⁻¹|}) atTop (𝓝 0) := by
    have hf : Measurable fun i : Fin (r + 1) => if i = a then (1:ℝ) else 0 := measurable_of_countable _
    have h2 := Access.average_prob (die r) hf Integrable.of_finite hκ
    have h3 : ∫ i, (if i = a then (1:ℝ) else 0) ∂(die r) = ((r:ℝ) + 1)⁻¹ := by
      have e : (fun i : Fin (r + 1) => if i = a then (1:ℝ) else 0) = ({a} : Set (Fin (r + 1))).indicator 1 := by
        funext i; by_cases h : i = a <;> simp [h]
      rw [e, integral_indicator_one (measurableSet_singleton a), Measure.real, die_single, ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp)]
      simp
    simp only [h3] at h2
    exact h2
  have h2 : Tendsto (fun n : ℕ => ∑ a, (Measure.pi fun _ : Fin n => die r) {l | κ ≤ |share l a - ((r:ℝ) + 1)⁻¹|}) atTop (𝓝 0) := by
    have h3 := tendsto_finsetSum (Finset.univ : Finset (Fin (r + 1))) fun a _ => h1 a
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  refine le_trans (measure_mono fun l hl => ?_) (measure_iUnion_fintype_le _ _)
  obtain ⟨a, ha⟩ := hl
  exact Set.mem_iUnion.2 ⟨a, ha.le⟩

/-- **Theorem 1, restricted fitting, failure, for matrix products.** Let `d / n → u²` with `u²` below the restricted
threshold. There is one level `ε > 0` such that, for every sequence of procedures whose products have `o(d)` columns
in total, the loss of the returned frame is above `ε` with probability tending to one. The seed carries independent
uniform labels and may carry anything else that is independent of the data. -/
theorem products_miss (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 ≤ u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ {m w : ℕ → ℕ}, Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0) →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
        (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) r) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)), (∀ k, Measurable (ℓ k)) →
        (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | shortfall Δ t (ℓ k x.1) x.2 ((P k).output (m k) x.1 x.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, κ, hκ, D₀, hP⟩ := products_floor Δ hr Z hu h
  refine ⟨ε, hε, fun {n d} hg {m w} hw Ω _ μ _ P ℓ hℓ hlaw => ?_⟩
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop.2 fun N => ?_
    obtain ⟨M, hM⟩ := exists_nat_ge (max 1 ((|u| + 1) ^ 2) * (N:ℝ))
    filter_upwards [hg.eventually one_pos M] with k hk
    exact Access.Plan.rows_grow (hg.pos k) hk.2 (hM.trans (by exact_mod_cast hk.1))
  have h1 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(κ * d k)))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun k => Real.exp (-(κ * d k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp hg.large).const_mul_atTop hκ)
    simpa using ENNReal.tendsto_ofReal h2
  have h2 := h1.add ((share_prob (r := r) hκ).comp hn)
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hg.eventually hκ (max D₀ 1), hw.eventually_le_const hκ] with k hk hk2
  have hd0 : (0:ℝ) < d k := by exact_mod_cast (le_max_right D₀ 1).trans hk.1
  have h3 := hP (n k) (d k) (w k) (m k) (hg.pos k) ((le_max_left _ _).trans hk.1) hk.2 ((div_le_iff₀ hd0).1 hk2) (Ω k) (μ k) (P k) (ℓ k) (hℓ k)
  refine h3.trans (add_le_add le_rfl (le_of_eq ?_))
  have hB : MeasurableSet {l : Fin (n k) → Fin (r + 1) | ∃ a, κ < |share l a - ((r:ℝ) + 1)⁻¹|} := (Set.toFinite _).measurableSet
  change _ = (Measure.pi fun _ : Fin (n k) => die r) _
  rw [← hlaw k, Measure.map_apply (hℓ k) hB]; rfl

/-- The same for procedures that read the labels and use no other seed. -/
theorem readers_miss (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 ≤ u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u → ∀ {m w : ℕ → ℕ}, Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0) →
      ∀ P : ∀ k, Procedure (Fin (n k) → Fin (r + 1)) (n k) (d k) (w k) r,
        Tendsto (fun k => dataLaw r (n k) (d k) {p | shortfall Δ t p.1 p.2 ((P k).output (m k) p.1 p.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hP⟩ := products_miss Δ hr Z hu h
  exact ⟨ε, hε, fun {n d} hg {m w} hw P => hP hg hw _ (fun k => Measure.pi fun _ => die r) P (fun _ l => l) (fun _ => measurable_id) fun _ => Measure.map_id⟩
end Multi
#print axioms Multi.products_floor
#print axioms Multi.products_miss
#print axioms Multi.readers_miss
