import Rank
import Gauss
import Overlap
/-! Two scores of one Gaussian row that are both large. The bounds hold for every correlation. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d : ℕ}

/-- The probability that the scores along `p` and `q` are both above `a`. -/
def meet (a : ℝ) (p q : Ev d) : ℝ := (stdGaussian (Ev d)).real {x | a < ⟪p, x⟫ ∧ a < ⟪q, x⟫}

theorem meet_nonneg (a : ℝ) (p q : Ev d) : 0 ≤ meet a p q := measureReal_nonneg

theorem tail_anti {a b : ℝ} (h : a ≤ b) : tail b ≤ tail a := measureReal_mono (Ioi_subset_Ioi h)

theorem score_tail {p : Ev d} (hp : ‖p‖ = 1) (a : ℝ) : (stdGaussian (Ev d)).real {x | a < ⟪p, x⟫} = tail a := by
  rw [tail, ← score_law hp, map_measureReal_apply (by fun_prop) measurableSet_Ioi]; rfl

theorem meet_le (a : ℝ) {p q : Ev d} (hp : ‖p‖ = 1) : meet a p q ≤ tail a := by
  rw [← score_tail hp]; exact measureReal_mono fun x hx => hx.1

/-- Both scores are large only if their sum is. -/
theorem meet_sum {a : ℝ} (ha : 0 ≤ a) {p q : Ev d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    meet a p q ≤ tail a * Real.exp (-(a ^ 2 * (1 - max ⟪p, q⟫ 0) / 4)) := by
  set s := max ⟪p, q⟫ 0 with hs
  have h0 : 0 ≤ s := le_max_right _ _
  have h1 : s ≤ 1 := max_le (by have := (abs_le.mp (abs_real_inner_le_norm p q)).2; rwa [hp, hq, mul_one] at this) zero_le_one
  refine le_trans ?_ (pair_tail ha h0 h1)
  have hsub : {x : Ev d | a < ⟪p, x⟫ ∧ a < ⟪q, x⟫} ⊆ {x | 2 * a < ⟪p + q, x⟫} := fun x hx => by
    show 2 * a < ⟪p + q, x⟫
    rw [inner_add_left]; linarith [hx.1, hx.2]
  rcases eq_or_ne (p + q) 0 with h | h
  · have e : {x : Ev d | 2 * a < ⟪p + q, x⟫} = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have : 2 * a < ⟪p + q, x⟫ := hx
      rw [h, inner_zero_left] at this; linarith
    refine (measureReal_mono hsub).trans ?_
    rw [e, measureReal_empty]; exact tail_nonneg _
  · have hn : 0 < ‖p + q‖ := norm_pos_iff.mpr h
    have hn2 : ‖p + q‖ ≤ √(2 + 2 * s) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_add_sq_real, hp, hq]; linarith [le_max_left ⟪p, q⟫ 0]
    have e : {x : Ev d | 2 * a < ⟪p + q, x⟫} = {x | 2 * a / ‖p + q‖ < ⟪‖p + q‖⁻¹ • (p + q), x⟫} := by
      ext x
      show 2 * a < ⟪p + q, x⟫ ↔ 2 * a / ‖p + q‖ < ⟪‖p + q‖⁻¹ • (p + q), x⟫
      rw [real_inner_smul_left, div_eq_inv_mul, mul_lt_mul_iff_right₀ (inv_pos.mpr hn)]
    refine (measureReal_mono hsub).trans ?_
    rw [e, score_tail (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])]
    exact tail_anti (div_le_div_of_nonneg_left (by linarith) hn hn2)

/-- Scores along orthogonal directions are independent. -/
theorem cross_law {p w : Ev d} (hp : ‖p‖ = 1) (h : ⟪p, w⟫ = 0) {S S' : Set ℝ} (hS : MeasurableSet S) (hS' : MeasurableSet S') :
    (stdGaussian (Ev d)).real {x | ⟪p, x⟫ ∈ S ∧ ⟪w, x⟫ ∈ S'} = (gaussianReal 0 1).real S * (stdGaussian (Ev d)).real {x | ⟪w, x⟫ ∈ S'} := by
  have hm : MeasurableSet {x : Ev d | ⟪p, x⟫ ∈ S ∧ ⟪w, x⟫ ∈ S'} :=
    ((by fun_prop : Measurable fun x : Ev d => ⟪p, x⟫) hS).inter ((by fun_prop : Measurable fun x : Ev d => ⟪w, x⟫) hS')
  conv_lhs => rw [← split_line hp]
  rw [map_measureReal_apply (onLine_cont p).measurable hm, mul_comm, ← measureReal_prod_prod]
  congr 1
  ext ⟨y, t⟩
  have h1 : ⟪p, onLine p (y, t)⟫ = t := by
    simp only [onLine, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp]; ring
  have h2 : ⟪w, onLine p (y, t)⟫ = ⟪w, y⟫ := by
    simp only [onLine, inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_comm p w, h]; ring
  show ⟪p, onLine p (y, t)⟫ ∈ S ∧ ⟪w, onLine p (y, t)⟫ ∈ S' ↔ ⟪w, y⟫ ∈ S' ∧ t ∈ S
  rw [h1, h2]; exact and_comm

theorem exp_gap {x : ℝ} (hx : 0 ≤ x) : min x 1 / 2 ≤ 1 - Real.exp (-x) := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]
    have h1 := Real.add_one_le_exp x
    have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (-x)
    have h4 : Real.exp (-x) * (1 + x) ≤ 1 := by nlinarith
    nlinarith
  · rw [min_eq_right h]
    have h1 : Real.exp (-x) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.add_one_le_exp 1
    nlinarith [Real.exp_pos (-1)]

/-- **The second score is often small near the threshold.** -/
theorem meet_loss {a : ℝ} (ha : 0 ≤ a) {p q : Ev d} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    meet a p q ≤ tail a * (1 - tail 1 / 2 * min (a * √(1 - ⟪p, q⟫ ^ 2)) 1) := by
  set s := ⟪p, q⟫ with hs
  have hs1 : |s| ≤ 1 := by have := abs_real_inner_le_norm p q; rwa [hp, hq, mul_one] at this
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hs1
  set c := √(1 - s ^ 2) with hc
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hc2 : c ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  rcases hc0.eq_or_lt with h | h
  · rw [← h, mul_zero, min_eq_left zero_le_one, mul_zero, sub_zero, mul_one]; exact meet_le a hp
  set w : Ev d := c⁻¹ • (s • p - q) with hw
  have hpw : ⟪p, w⟫ = 0 := by
    rw [hw, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hp, ← hs]; ring
  have hw1 : ‖w‖ = 1 := by
    have h1 : ‖s • p - q‖ ^ 2 = c ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hp, hq, real_inner_smul_left, ← hs, hc2, mul_one, Real.norm_eq_abs, sq_abs]; ring
    have h2 : ‖s • p - q‖ = c := (pow_left_inj₀ (norm_nonneg _) hc0 two_ne_zero).mp h1
    rw [hw, norm_smul, h2, norm_inv, Real.norm_eq_abs, abs_of_pos h, inv_mul_cancel₀ h.ne']
  have hqw : q = s • p - c • w := by rw [hw, smul_smul, mul_inv_cancel₀ h.ne', one_smul]; abel
  let N : Set (Ev d) := {x | ⟪p, x⟫ ∈ Ioc a (a + c) ∧ ⟪w, x⟫ ∈ Ioi 1}
  have hNm : MeasurableSet N := ((by fun_prop : Measurable fun x : Ev d => ⟪p, x⟫) measurableSet_Ioc).inter ((by fun_prop : Measurable fun x : Ev d => ⟪w, x⟫) measurableSet_Ioi)
  have hN : (stdGaussian (Ev d)).real N = (tail a - tail (a + c)) * tail 1 := by
    rw [cross_law hp hpw measurableSet_Ioc measurableSet_Ioi]
    congr 1
    · rw [← Ioi_sdiff_Ioi, measureReal_sdiff (Ioi_subset_Ioi (by linarith)) measurableSet_Ioi]; rfl
    · exact score_tail hw1 1
  have hd : Disjoint {x : Ev d | a < ⟪p, x⟫ ∧ a < ⟪q, x⟫} N := by
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    have h1 : a < ⟪q, x⟫ := hx.2
    have h2 : a < ⟪p, x⟫ := hx.1
    have h3 : ⟪p, x⟫ ≤ a + c := hx'.1.2
    have h4 : 1 < ⟪w, x⟫ := hx'.2
    rw [hqw, inner_sub_left, real_inner_smul_left, real_inner_smul_left] at h1
    nlinarith [(abs_le.mp hs1).2]
  have h5 : meet a p q + (tail a - tail (a + c)) * tail 1 ≤ tail a := by
    rw [← hN, meet, ← measureReal_union hd hNm, ← score_tail hp]
    refine measureReal_mono fun x hx => ?_
    rcases hx with hx | hx
    · exact hx.1
    · exact hx.1.1
  have h6 : tail (a + c) ≤ tail a * Real.exp (-(a * c)) :=
    (tail_shift (by linarith)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (tail_nonneg a))
  have h7 := exp_gap (mul_nonneg ha hc0)
  have h8 : tail a * (min (a * c) 1 / 2) ≤ tail a - tail (a + c) := by
    have := mul_le_mul_of_nonneg_left h7 (tail_nonneg a); linarith
  have h9 := mul_le_mul_of_nonneg_right h8 (tail_nonneg 1)
  linarith

theorem tail_pos (a : ℝ) : 0 < tail a := by
  have h1 : Measure.IsOpenPosMeasure (gaussianReal 0 1) := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  exact ENNReal.toReal_pos (isOpen_Ioi.measure_pos _ nonempty_Ioi).ne' (measure_ne_top _ _)

/-- **The scalar estimate at large overlaps.** The gain from two large scores is paid for by the volume of nearby directions. -/
theorem meet_paid (c₀ : ℝ) : ∃ q₀ C₀ : ℝ, 7 / 8 < q₀ ∧ q₀ < 1 ∧ ∀ C ≥ C₀, ∀ᶠ a : ℝ in atTop, 1 < a ∧ 0 < Real.log a ∧
    0 < Real.log a + Real.log (Real.log a) - C ∧ Real.log a + Real.log (Real.log a) - C ≤ 2 * Real.log a ∧
      ∀ α, 0 ≤ α → α * tail a ≤ Real.log a + Real.log (Real.log a) - C →
      ∀ {d : ℕ} {p q : Ev d}, ‖p‖ = 1 → ‖q‖ = 1 → q₀ ≤ ⟪p, q⟫ → ⟪p, q⟫ < 1 → α * meet a p q + Real.log (1 - ⟪p, q⟫ ^ 2) / 2 ≤ -c₀ := by
  set κ := tail 1 / 2 with hκ
  have hκ0 : 0 < κ := half_pos (tail_pos 1)
  set η := min (1 / 16) (Real.exp (-2 * c₀ - 2) / 2) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  refine ⟨1 - η, c₀ - 1 - Real.log (κ / 2), by linarith, by linarith, fun C hC => ?_⟩
  have hlog (K : ℝ) : ∀ᶠ a : ℝ in atTop, K ≤ Real.log a := Real.tendsto_log_atTop.eventually_ge_atTop K
  have hll (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a : ℝ in atTop, Real.log (Real.log a) ≤ ε * Real.log a := by
    have h1 := (Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop).bound hε
    filter_upwards [h1, hlog 0] with a h2 h3
    simp only [Function.comp, id, Real.norm_eq_abs, abs_of_nonneg h3] at h2
    exact (le_abs_self _).trans h2
  filter_upwards [hlog (2 * |C| + 1), hlog (4 * |c₀|), hlog ((|C| + |Real.log 5| + |c₀|) * 4 / κ), hll (κ / 4) (by positivity), hll (1 / 2) (by norm_num), eventually_ge_atTop (512:ℝ)] with a h1 h2 h3 h4 h5 h6
  have hL : 1 ≤ Real.log a := by linarith [abs_nonneg C]
  have hL2 : 0 ≤ Real.log (Real.log a) := Real.log_nonneg hL
  have hC1 := abs_le.mp (le_refl |C|)
  have hc1 := abs_le.mp (le_refl |c₀|)
  have hb1 := abs_le.mp (le_refl |Real.log 5|)
  rw [div_le_iff₀ hκ0] at h3
  have hcut : Multi.Rare.Cutoff (Real.log a) (Real.log a + Real.log (Real.log a) - C) c₀ κ C 5 a := by
    refine ⟨by linarith, hκ0, rfl, by linarith, by linarith, by linarith, by nlinarith, ?_, by linarith, ?_, rfl, by linarith, by norm_num⟩
    · have := Real.add_one_le_exp (25 / 8)
      have h7 : (8:ℝ) ≤ Real.exp (25 / 8) := by
        have h8 := Real.add_one_le_exp (25 / 16)
        have h9 : Real.exp (25 / 8) = Real.exp (25 / 16) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h10 : Real.exp (25 / 16) = Real.exp (25 / 32) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; norm_num
        have h11 := Real.add_one_le_exp (25 / 32)
        nlinarith
      rw [show -((5:ℝ) ^ 2) / 8 = -(25 / 8) by norm_num, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    · have h7 := Real.add_one_le_exp (a / 16)
      have h8 : Real.exp (a / 8) = Real.exp (a / 16) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have h9 : Real.log a ≤ a := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), h8]
      nlinarith
  refine ⟨by linarith, by linarith, by linarith [hcut.half], hcut.twice, fun α hα hαp d p q hp hq hs hs1 => ?_⟩
  set s := ⟪p, q⟫ with hsd
  have hp0 := tail_pos a
  have hs0 : 0 ≤ s := by linarith
  have hsq : s ^ 2 < 1 := by nlinarith
  have hm : α * meet a p q = α * tail a * (meet a p q / tail a) := by field_simp
  rw [hm]
  refine hcut.overlap hαp (div_nonneg (meet_nonneg _ _ _) hp0.le) hsq ?_ ?_ ?_
  · rw [div_le_iff₀ hp0, mul_comm _ (tail a)]; exact meet_loss (by linarith) hp hq
  · rw [div_le_iff₀ hp0, mul_comm _ (tail a)]
    have := meet_sum (a := a) (by linarith) hp hq
    rw [← hsd, max_eq_left hs0] at this
    refine this.trans (le_of_eq ?_)
    congr 2; ring
  · have h7 : 1 - s ^ 2 ≤ Real.exp (-2 * c₀ - 2) := by
      have : η ≤ Real.exp (-2 * c₀ - 2) / 2 := min_le_right _ _
      nlinarith
    have h8 := Real.log_le_log (by linarith) h7
    rw [Real.log_exp] at h8; linarith
end Multi
#print axioms Multi.meet_paid
