import Turn
/-! Averages over the label, the past and the future at a date. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

section Flow
variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C (coin r) μ)

theorem label_meas' {X F : Type*} [MeasurableSpace X] [MeasurableSpace F] {f : Fin (r + 1) → X → F} (h : ∀ l, Measurable (f l)) :
    Measurable fun p : Ev (r + 1) × X => f (lab p.1) p.2 :=
  (measurable_from_prod_countable_right (f := fun p : Fin (r + 1) × X => f p.1 p.2) h).comp ((lab_meas.comp measurable_fst).prodMk measurable_snd)

theorem past_psd (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (C.S s).PosSemidef := by
  have := C.mono 0 s le_rfl h0 h1
  rwa [hC, sub_zero] at this

theorem next_psd {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : (1 - C.S s).PosSemidef := by
  have := C.mono s 1 h0 h1 le_rfl
  rwa [C.last] at this

/-- The label, the past and the future at a date. -/
theorem parts_law (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : μ.map (fun ω => ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω)) =
    ((coin r).prod (gau (C.S s))).prod (gau (1 - C.S s)) := by
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hm : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  rw [law_prod (Y.F.le s) hm hd (Y.indep s 1 h0 h1 le_rfl), Y.law s 1 h0 h1 le_rfl, C.last]
  congr 1
  have hd2 := (B_meas Y h0 h1).sub (B_meas Y le_rfl zero_le_one)
  have h2 := law_prod (Y.F.le 0) Y.mark_meas hd2 (Y.indep 0 s le_rfl h0 h1)
  rw [Y.mark_law, Y.law 0 s le_rfl h0 h1, hC, sub_zero] at h2
  rw [← h2]
  refine Measure.map_congr ?_
  filter_upwards [start_ae Y hC] with ω h
  rw [Pi.sub_apply, h, sub_zero]

/-- Averages over a label, a past and a future. -/
theorem mean_parts (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) {f : Fin (r + 1) → Ev r × Ev r → ℝ} (hf : ∀ l, Measurable (f l))
    (hi : ∀ l, Integrable (f l) ((gau (C.S s)).prod (gau (1 - C.S s)))) :
    Integrable (fun ω => f (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω)) μ ∧
    ∫ ω, f (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω) ∂μ = ((r:ℝ) + 1)⁻¹ * ∑ l, ∫ p, f l p ∂((gau (C.S s)).prod (gau (1 - C.S s))) := by
  have hm : Measurable fun ω => ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) :=
    ((mark_meas' Y).prodMk (B_meas Y h0 h1)).prodMk ((B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1))
  have hm' := MeasurableEquiv.prodAssoc.measurable.comp hm
  have hl : μ.map (fun ω => (Y.mark ω, (Y.B s ω, (Y.B 1 - Y.B s) ω))) = (coin r).prod ((gau (C.S s)).prod (gau (1 - C.S s))) := by
    rw [← Measure.prodAssoc_prod, ← parts_law Y hC h0 h1, Measure.map_map MeasurableEquiv.prodAssoc.measurable hm]; rfl
  have hg := label_meas' hf
  have h2 : Integrable (fun p : Ev (r + 1) × (Ev r × Ev r) => f (lab p.1) p.2) ((coin r).prod ((gau (C.S s)).prod (gau (1 - C.S s)))) := by
    rw [integrable_prod_iff hg.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun x => hi (lab x), (coin_int _).1⟩
  refine ⟨by rw [← hl] at h2; exact h2.comp_measurable hm', ?_⟩
  rw [← integral_map (φ := fun ω => (Y.mark ω, (Y.B s ω, (Y.B 1 - Y.B s) ω))) hm'.aemeasurable (f := fun p : Ev (r + 1) × (Ev r × Ev r) => f (lab p.1) p.2)
    (by rw [hl]; exact hg.aestronglyMeasurable), hl, integral_prod _ h2, (coin_int _).2, smul_eq_mul]
  simp_rw [lab_tag]

end Flow
end Multi
#print axioms Multi.mean_parts
