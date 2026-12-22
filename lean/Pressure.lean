import Above
import Pursuit.MarkedFormula
/-! Theorem 1 of the projection pursuit paper, for labels that are uniform on the vertices: the pressure formula. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

instance frame_borel (d r : ℕ) : BorelSpace (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (BorelSpace (Fin d → Fin r → ℝ))

theorem coin_lab : (coin r).map lab = die r := by
  have hs (l : Fin (r + 1)) (i : Fin (r + 1)) : Measure.dirac (tag i) (lab ⁻¹' {l}) = if i = l then 1 else 0 := by
    rw [Measure.dirac_apply' _ (lab_meas (measurableSet_singleton l))]
    by_cases h : i = l
    · rw [if_pos h, Set.indicator_of_mem (by simp [lab_tag, h])]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (by simp [lab_tag, h])]
  refine Measure.ext_of_singleton fun l => ?_
  rw [Measure.map_apply lab_meas (measurableSet_singleton l), die_single, coin, Measure.smul_apply, Measure.finsetSum_apply]
  simp_rw [hs]
  simp

theorem die_tag : (die r).map tag = coin r := by
  have h : (coin r).map (tag ∘ lab) = coin r := by
    have h1 : tag ∘ lab =ᵐ[coin r] id := lab_ae fun i => by simp [lab_tag]
    rw [Measure.map_congr h1, Measure.map_id]
  rw [← coin_lab, Measure.map_map (measurable_of_countable _) lab_meas, h]

theorem tags_meas (n : ℕ) : Measurable (tags (r := r) (n := n)) :=
  measurable_pi_lambda _ fun i => (measurable_of_countable (tag (r := r))).comp (measurable_pi_apply i)

/-- The labels as marks, with the data. -/
theorem all_marks (n d : ℕ → ℕ) [∀ k, NeZero (n k)] (k : ℕ) : (allLaw r n d).map (fun ω => (tags (first (n k) ω.1), ω.2 k)) =
    (Measure.pi fun _ : Fin (n k) => coin r).prod (gaussMatrix (n k) (d k)) := by
  have e : (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => (tags (first (n k) ω.1), ω.2 k)) =
      Prod.map (tags (r := r)) id ∘ fun ω => (first (n k) ω.1, ω.2 k) := rfl
  have h : (Measure.pi fun _ : Fin (n k) => die r).map (tags (r := r)) = Measure.pi fun _ => coin r := by
    have h1 : ∀ _ : Fin (n k), AEMeasurable (tag (r := r)) (die r) := fun _ => (measurable_of_countable _).aemeasurable
    have h2 := Measure.pi_map_pi h1
    simp only [die_tag] at h2
    exact h2
  rw [e, ← Measure.map_map ((tags_meas _).prodMap measurable_id) (all_data_meas k), all_data, dataLaw,
    ← Measure.map_prod_map _ _ (tags_meas _) measurable_id, Measure.map_id, h]

theorem pressure_base (hr : 0 < r) {n d : ℕ → ℕ} [∀ k, NeZero (n k)] {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)}
    [∀ k, IsProbabilityMeasure (σ k)] {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
    (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Projection.Rotation.Invariant (σ k)) :
    PressureFormula (r := r) (n := n) (d := d) σ α := fun L B H hH => by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.1 hr
  exact formula_sure hc hn hα hd hσ (μ := allLaw r n d) (θ := fun k ω => tags (first (n k) ω.1)) (X := fun k ω => ω.2 k)
    (fun k => (((tags_meas _).comp ((first_meas _).comp measurable_fst)).prodMk (all_x k)).aemeasurable) (all_marks n d) hH

/-- **Theorem 1 of the projection pursuit paper**, for labels that are uniform on the vertices: for every uniform law on
frames and all sizes in proportion, the pressure formula holds. -/
theorem pressure_formula (hr : 0 < r) {n d : ℕ → ℕ} [∀ k, NeZero (n k)] [mi : ∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
    [bi : ∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)] {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)}
    [∀ k, IsProbabilityMeasure (σ k)] {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
    (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Projection.Rotation.Invariant (σ k)) :
    PressureFormula (r := r) (n := n) (d := d) σ α := by
  obtain rfl : mi = fun k => (MeasurableSpace.pi : MeasurableSpace (Fin (d k) → Fin r → ℝ)) :=
    funext fun k => (bi k).measurable_eq.trans (frame_borel (d k) r).measurable_eq.symm
  exact pressure_base hr hc hn hα hd hσ
end Multi
#print axioms Multi.pressure_formula
