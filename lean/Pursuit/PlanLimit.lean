import Pursuit.Plans
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.LevyConvergence
/-! Plans of bounded energy have limits. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {N : ℕ}

theorem Plan.noise_law {b : ℕ → Mt r} {ρ : Measure Θ} {π : Measure (Rec Θ r N)} (h : Plan b ρ π) {k : ℕ} (hk : k < N) :
    π.map (nz k) = gau (b k) := by
  have := h.prob
  have hc := (cut_cont (Θ := Θ) (r := r) (N := N) k (k + 1)).measurable
  have : IsProbabilityMeasure (π.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hc.aemeasurable
  have h1 := congrArg (Measure.map Prod.snd) (h.fresh k hk)
  rw [Measure.map_map measurable_snd (hc.prodMk (nz_cont k).measurable), Measure.map_snd_prod] at h1
  exact (show π.map (nz k) = _ from h1).trans (by simp)

/-- A large record has a large mark, a large increment, or large controls. -/
theorem rec_large {R : ℝ} (hR : 0 < R) (z : Rec Θ r N) (h : R < ‖z‖) :
    R < ‖z.1‖ ∨ (∃ k ∈ Finset.range N, R < ‖nz k z‖) ∨ R ^ 2 ≤ size z := by
  rw [Prod.norm_def, lt_max_iff, Prod.norm_def, lt_max_iff] at h
  rcases h with h | h | h
  · exact Or.inl h
  · right; left
    by_contra hh
    push Not at hh
    refine absurd h (not_lt.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_))
    have := hh i (Finset.mem_range.mpr i.2)
    rwa [nz, dif_pos i.2] at this
  · right; right
    by_contra hh
    refine absurd h (not_lt.mpr ((pi_norm_le_iff_of_nonneg hR.le).mpr fun i => ?_))
    have h1 : ‖ct (i:ℕ) z‖ ^ 2 ≤ size z := Finset.single_le_sum (f := fun j => ‖ct j z‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_range.mpr i.2)
    rw [ct, dif_pos i.2] at h1
    exact (sq_le_sq₀ (norm_nonneg _) hR.le).mp (h1.trans (not_le.mp hh).le)

theorem tail_tendsto {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E] [SecondCountableTopology E]
    (P : Measure E) [IsProbabilityMeasure P] : Tendsto (fun R : ℝ => P {x | R < ‖x‖}) atTop (𝓝 0) := by
  have h := tendsto_measure_norm_gt_of_isTightMeasureSet (isTightMeasureSet_singleton (μ := P))
  simpa using h

/-- The centered Gaussian law, as a probability measure. -/
def gauP (a : Mt r) : ProbabilityMeasure (Ev r) := ⟨gau a, inferInstance⟩

/-- Gaussian laws depend continuously on the covariance. -/
theorem gau_tendsto {b : ℕ → Mt r} {a : Mt r} (hb : ∀ n, (b n).PosSemidef) (ha : a.PosSemidef) (h : Tendsto b atTop (𝓝 a)) :
    Tendsto (fun n => gauP (b n)) atTop (𝓝 (gauP a)) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  have hc : Continuous fun M : Mt r => Complex.exp (((⟪t, (0 : Ev r)⟫ : ℝ) : ℂ) * Complex.I - ((t.ofLp ⬝ᵥ M *ᵥ t.ofLp : ℝ) : ℂ) / 2) := by
    have h1 : Continuous fun M : Mt r => t.ofLp ⬝ᵥ M *ᵥ t.ofLp :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    fun_prop
  have h2 := (hc.tendsto a).comp h
  have h3 : charFun (gauP a : Measure (Ev r)) t =
      Complex.exp (((⟪t, (0 : Ev r)⟫ : ℝ) : ℂ) * Complex.I - ((t.ofLp ⬝ᵥ a *ᵥ t.ofLp : ℝ) : ℂ) / 2) := charFun_multivariateGaussian ha t
  rw [h3]
  exact h2.congr fun n => (charFun_multivariateGaussian (hb n) t).symm

/-- A weakly convergent sequence has uniformly small tails. -/
theorem tails_tendsto {γ : ℕ → ProbabilityMeasure (Ev r)} {γ₀ : ProbabilityMeasure (Ev r)}
    (h : Tendsto γ atTop (𝓝 γ₀)) : Tendsto (fun R : ℝ => ⨆ n, (γ n : Measure (Ev r)) {x | R < ‖x‖}) atTop (𝓝 0) := by
  have h1 := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp h
  have h2 := tendsto_measure_norm_gt_of_isTightMeasureSet
    (isTightMeasureSet_of_tendsto_charFun (μ := fun n => (γ n : Measure (Ev r))) (f := charFun (γ₀ : Measure (Ev r))) (by fun_prop) h1)
  simpa only [iSup_range] using h2

/-- Plans of bounded energy with convergent increments are tight. -/
theorem plans_tight {b : ℕ → ℕ → Mt r} {b₀ : ℕ → Mt r}
    (hb : ∀ k < N, Tendsto (fun n => gauP (b n k)) atTop (𝓝 (gauP (b₀ k))))
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    IsTightMeasureSet {π : Measure (Rec Θ r N) | ∃ n, Plan (b n) ρ π ∧ energy π ≤ c} := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have h1 : Tendsto (fun R : ℝ => ρ {x | R < ‖x‖} + (∑ k ∈ Finset.range N, ⨆ n, (gauP (b n k) : Measure (Ev r)) {x | R < ‖x‖}) + c / ENNReal.ofReal (R ^ 2)) atTop (𝓝 0) := by
    have a1 := tail_tendsto ρ
    have a2 := tendsto_finsetSum (Finset.range N) fun k hk => tails_tendsto (γ := fun n => gauP (b n k)) (hb k (Finset.mem_range.mp hk))
    have a3 : Tendsto (fun R : ℝ => c / ENNReal.ofReal (R ^ 2)) atTop (𝓝 0) :=
      ENNReal.Tendsto.const_div (ENNReal.tendsto_ofReal_atTop.comp (tendsto_pow_atTop two_ne_zero)) (Or.inr hc) |> fun h => by simpa using h
    simpa using (a1.add a2).add a3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  refine iSup₂_le fun π hπ => ?_
  obtain ⟨n, hπ, he⟩ := hπ
  have hs : {z : Rec Θ r N | R < ‖z‖} ⊆ ({z | R < ‖z.1‖} ∪ ⋃ k ∈ Finset.range N, {z | R < ‖nz k z‖}) ∪ {z | ENNReal.ofReal (R ^ 2) ≤ ENNReal.ofReal (size z)} := by
    intro z hz
    rcases rec_large hR z hz with h | ⟨k, hk, h⟩ | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨k, hk, h⟩))
    · exact Or.inr (ENNReal.ofReal_le_ofReal h)
  have hmΘ : MeasurableSet {x : Θ | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  have hmE : MeasurableSet {x : Ev r | R < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  refine (measure_mono hs).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ ?_)) ?_))
  · rw [← hπ.mark, Measure.map_apply measurable_fst hmΘ]; rfl
  · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine le_trans (le_of_eq ?_) (le_iSup (fun n => (gauP (b n k) : Measure (Ev r)) {x | R < ‖x‖}) n)
    show _ = gau (b n k) {x | R < ‖x‖}
    rw [← hπ.noise_law (Finset.mem_range.mp hk), Measure.map_apply (nz_cont k).measurable hmE]; rfl
  · rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact (mul_meas_ge_le_lintegral (size_cont.measurable.ennreal_ofReal) _).trans he

/-- **Limits of plans whose increments converge.** -/
theorem plans_limits {b : ℕ → ℕ → Mt r} {b₀ : ℕ → Mt r}
    (hb : ∀ k < N, Tendsto (fun n => gauP (b n k)) atTop (𝓝 (gauP (b₀ k))))
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (p : ℕ → ProbabilityMeasure (Rec Θ r N)) (hp : ∀ k, Plan (b k) ρ (p k : Measure (Rec Θ r N))) (he : ∀ k, energy (p k : Measure (Rec Θ r N)) ≤ c) :
    ∃ (π : ProbabilityMeasure (Rec Θ r N)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 π) ∧
      Plan b₀ ρ (π : Measure (Rec Θ r N)) ∧ energy (π : Measure (Rec Θ r N)) ≤ c := by
  have hK := isCompact_closure_of_isTightMeasureSet (S := {π : ProbabilityMeasure (Rec Θ r N) | ∃ n, Plan (b n) ρ (π : Measure (Rec Θ r N)) ∧
    energy (π : Measure (Rec Θ r N)) ≤ c}) ((plans_tight hb ρ hc).subset (by rintro _ ⟨π, h, rfl⟩; exact h))
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric (ProbabilityMeasure (Rec Θ r N))
  obtain ⟨π, _, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := p) fun k => subset_closure ⟨k, hp k, he k⟩
  refine ⟨π, φ, hφ, hlim, ⟨inferInstance, ?_, fun k hk => ?_⟩, ?_⟩
  · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim (f := (Prod.fst : Rec Θ r N → Θ)) continuous_fst
    have h2 : (fun j => ((p ∘ φ) j).map (continuous_fst (X := Θ) (Y := (Fin N → Ev r) × (Fin (N + 1) → Ev r))).measurable.aemeasurable) =
        fun _ => (⟨ρ, inferInstance⟩ : ProbabilityMeasure Θ) := by
      funext j; exact Subtype.ext (hp (φ j)).mark
    rw [h2] at h1
    have h5 := tendsto_nhds_unique h1 tendsto_const_nhds
    exact congrArg (fun P : ProbabilityMeasure Θ => (P : Measure Θ)) h5
  · have hcc := cut_cont (Θ := Θ) (r := r) (N := N) k (k + 1)
    have hcn := hcc.prodMk (nz_cont (Θ := Θ) (r := r) (N := N) k)
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hcn
    have h2 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim hcc
    let γ (n : ℕ) : ProbabilityMeasure (Ev r) := gauP (b n k)
    have h3 := (ProbabilityMeasure.continuous_prod (α := Rec Θ r N) (β := Ev r)).continuousAt.tendsto.comp (h2.prodMk_nhds ((hb k hk).comp hφ.tendsto_atTop))
    have h4 : (fun j => ((p ∘ φ) j).map hcn.measurable.aemeasurable) = (fun μ : ProbabilityMeasure (Rec Θ r N) × ProbabilityMeasure (Ev r) => μ.1.prod μ.2) ∘
        fun j => (((p ∘ φ) j).map hcc.measurable.aemeasurable, γ (φ j)) := by
      funext j; exact Subtype.ext ((hp (φ j)).fresh k hk)
    rw [h4] at h1
    have h5 := tendsto_nhds_unique h1 h3
    exact congrArg (fun P : ProbabilityMeasure (Rec Θ r N × Ev r) => (P : Measure (Rec Θ r N × Ev r))) h5
  · refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (μs := fun j => ((p ∘ φ) j : Measure (Rec Θ r N)))
      size_cont size_nonneg fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hG).trans ?_
    exact liminf_le_of_le (by isBoundedDefault) fun a ha => by
      obtain ⟨j, hj⟩ := ha.exists
      exact hj.trans (he (φ j))

/-- **Limits of plans.** -/
theorem plans_limit {b : ℕ → Mt r} {ρ : Measure Θ} [IsProbabilityMeasure ρ] {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (p : ℕ → ProbabilityMeasure (Rec Θ r N)) (hp : ∀ k, Plan b ρ (p k : Measure (Rec Θ r N))) (he : ∀ k, energy (p k : Measure (Rec Θ r N)) ≤ c) :
    ∃ (π : ProbabilityMeasure (Rec Θ r N)) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (p ∘ φ) atTop (𝓝 π) ∧
      Plan b ρ (π : Measure (Rec Θ r N)) ∧ energy (π : Measure (Rec Θ r N)) ≤ c :=
  plans_limits (b := fun _ => b) (fun _ _ => tendsto_const_nhds) hc p hp he
end Projection.Law
#print axioms Projection.Law.plans_limits
#print axioms Projection.Law.plans_limit
