import Choose
import Named
import Haar
import Zero
import ResCubic
import Lower
/-! The two thresholds compared. The restricted procedures above the restricted threshold are frames that fit every row, so
the unrestricted threshold is not larger. This uses the pressure formula of the projection pursuit paper. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Procedure Growing)
variable {r : ℕ} (Δ : Simplex r)

instance frame_borel (d r : ℕ) : BorelSpace (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin r → ℝ))

/-- **Theorem 1 of the projection pursuit paper**, for labels that are uniform on the vertices: for every uniform law on
frames and all sizes in proportion, the pressure formula holds. This is a hypothesis: it is not proved here. -/
def PressureTheorem (r : ℕ) : Prop := ∀ (n d : ℕ → ℕ) [∀ k, NeZero (n k)] (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ))
  [∀ k, IsProbabilityMeasure (σ k)] (c α : ℝ), 0 < c → (∀ᶠ k : ℕ in atTop, c * k ≤ n k) → 0 < α →
    Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α) → (∀ k, Projection.Rotation.Invariant (σ k)) →
      PressureFormula (r := r) (n := n) (d := d) σ α

theorem fits_shortfall {n d : ℕ} {t : ℝ} {p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)} {U : Matrix (Fin d) (Fin r) ℝ}
    (h : fitsBy Δ t p U) : shortfall Δ t p.1 p.2 U = 0 := by
  rw [shortfall, Finset.sum_eq_zero, mul_zero, Real.sqrt_zero]
  intro i _
  rw [Metric.infDist_zero_of_mem (h i)]; norm_num

/-- Sizes in a given ratio. -/
theorem sizes (r : ℕ) {v : ℝ} (hv : 0 < v) : ∃ d : ℕ → ℕ, (∀ k, r ≤ d k) ∧ Tendsto (fun k => (d k : ℝ) / (k + 1 : ℕ)) atTop (𝓝 v) ∧
    Tendsto d atTop atTop := by
  refine ⟨fun k => r + ⌈v * (k + 1 : ℕ)⌉₊, fun k => Nat.le_add_right _ _, ?_, ?_⟩
  · have h1 : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have h2 := ((tendsto_const_nhds (x := (r : ℝ))).div_atTop h1).add ((tendsto_nat_ceil_mul_div_atTop hv.le).comp h1)
    rw [zero_add] at h2
    refine h2.congr fun k => ?_
    simp only [Function.comp_apply, Nat.cast_add]
    rw [← add_div]
  · refine tendsto_atTop_mono (fun k => Nat.le_add_left _ r) (tendsto_nat_ceil_atTop.comp (Tendsto.const_mul_atTop hv ?_))
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)

variable (hr : 0 < r) (Z : Paths r) (W : Systems r (coin r)) (hP : PressureTheorem r)
include hP

/-- **The unrestricted threshold is at most the restricted one.** -/
theorem all_le_res (t : ℝ) : deltaAll Δ hr W t ≤ deltaRes Δ hr Z t := by
  by_contra hlt
  push Not at hlt
  obtain ⟨v, h1, h2⟩ := exists_between hlt
  have hv : 0 < v := ((deltaRes_curve Δ hr Z).2.2.1 t).trans h1
  obtain ⟨d, hd1, hd2, hd3⟩ := sizes r hv
  have hsq : (√v) ^ 2 = v := Real.sq_sqrt hv.le
  choose σ hσ1 hσ2 using fun k => haar_frame (hd1 k)
  have hg : Growing (fun k => k + 1) d (√v) := ⟨fun k => Nat.succ_pos k, hd3, (Real.continuous_sqrt.tendsto v).comp hd2⟩
  have hα : Tendsto (fun k => ((k + 1 : ℕ) : ℝ) / d k) atTop (𝓝 v⁻¹) := (hd2.inv₀ hv.ne').congr fun k => inv_div _ _
  have hn : ∀ᶠ k : ℕ in atTop, (1:ℝ) * k ≤ (k + 1 : ℕ) := Eventually.of_forall fun k => by push_cast; linarith
  obtain ⟨K, m, P, _, _, h3, _⟩ := products_meet Δ hr Z (Real.sqrt_pos.2 hv) (by rwa [hsq]) hg hd1
  obtain ⟨ε, hε, h4⟩ := (unrestricted Δ hr W one_pos hn (inv_pos.2 hv) hα (by rw [hsq, inv_inv]) (Real.sqrt_pos.2 hv) hσ2
    (hP (fun k => k + 1) d σ 1 v⁻¹ one_pos hn (inv_pos.2 hv) hα hσ2) t).1 (by rwa [hsq])
  have h5 : (1 : ℝ≥0∞) ≤ 0 := le_of_tendsto_of_tendsto' h3 h4 fun k => measure_mono fun p hp =>
    ⟨_, (P k).orth _, (fits_shortfall Δ hp).trans_le hε.le⟩
  exact absurd h5 (by simp)

/-- **For nonnegative margins the thresholds agree** with the threshold of the simplest procedure. -/
theorem all_eq_base {t : ℝ} (ht : 0 ≤ t) : deltaAll Δ hr W t = base Δ t := by
  obtain ⟨Z⟩ := paths_exist r
  exact le_antisymm ((all_le_res Δ hr Z W hP t).trans_eq (res_eq_base Δ hr Z ht)) (base_le_all Δ hr W t)

/-- **Theorem 1, the thresholds.** For nonnegative margins both are the base value. For negative margins both are larger, the
unrestricted one is at most the restricted one, and near zero the differences are of cubic order. -/
theorem thresholds : (∀ t, 0 ≤ t → deltaAll Δ hr W t = base Δ t ∧ deltaRes Δ hr Z t = base Δ t) ∧
    (∀ t < 0, base Δ t < deltaAll Δ hr W t ∧ deltaAll Δ hr W t ≤ deltaRes Δ hr Z t) ∧
    ∃ c > 0, ∃ C > 0, ∃ t₀ > 0, ∀ t, -t₀ ≤ t → t < 0 → base Δ t + c * |t| ^ 3 ≤ deltaAll Δ hr W t ∧
      deltaAll Δ hr W t ≤ deltaRes Δ hr Z t ∧ deltaRes Δ hr Z t ≤ base Δ t + C * |t| ^ 3 := by
  refine ⟨fun t ht => ⟨all_eq_base Δ hr W hP ht, res_eq_base Δ hr Z ht⟩, fun t ht => ⟨all_gt_base Δ hr W ht, all_le_res Δ hr Z W hP t⟩, ?_⟩
  obtain ⟨c, hc, a, ha, h1⟩ := all_cubic Δ hr W
  obtain ⟨C, hC, b, hb, h2⟩ := res_cubic Δ hr Z
  refine ⟨c, hc, C, hC, min a b, lt_min ha hb, fun t h3 h4 => ⟨h1 t ?_ h4, all_le_res Δ hr Z W hP t, h2 t ?_ h4⟩⟩
  · linarith [min_le_left a b]
  · linarith [min_le_right a b]
end Multi
#print axioms Multi.all_le_res
#print axioms Multi.thresholds
