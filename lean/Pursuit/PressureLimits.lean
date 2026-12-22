import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! The two refinement quantifiers are deliberately separate. The final
subsequence may depend on the amplitudes and time. No measurable selection
of a limiting overlap path is used. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Projection.Pressure

def Lower (x : ℕ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, b-ε ≤ x n

variable {x y : ℕ → ℝ} {b c : ℝ}

theorem lower_of_limit (h : Tendsto x atTop (𝓝 c)) (hc : b ≤ c) : Lower x b :=
  fun _ he => (h.eventually (lt_mem_nhds (sub_lt_self _ he |>.trans_le hc))).mono
    (fun _ hx => le_of_lt hx)

theorem Lower.add (hx : Lower x b) (hy : Lower y c) : Lower (fun n => x n + y n) (b+c) := by
  intro ε he
  filter_upwards [hx _ (half_pos he),hy _ (half_pos he)] with n hn hn'
  linarith

theorem Lower.mono (h : Lower x b) (hc : c ≤ b) : Lower x c := by
  intro ε he
  filter_upwards [h ε he] with n hn
  linarith

theorem refine_lower (h : ∀ φ : ℕ → ℕ, StrictMono φ →
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Lower (fun n => x (φ (ψ n))) b) : Lower x b := by
  intro ε he
  by_contra hh
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hh)
  obtain ⟨ψ,_,good⟩ := h φ hφ
  obtain ⟨i,hi⟩ := (good ε he).exists
  exact hbad (ψ i) hi

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Ω → ℝ}

theorem lower_integral (hi : ∀ n, Integrable (F n) μ) (hc : ∀ n, ∀ᵐ w ∂μ, c ≤ F n w)
    (h : ∀ᵐ w ∂μ, Lower (fun n => F n w) b) :
    Lower (fun n => ∫ w, F n w ∂μ) b := by
  intro ε he
  let r := b-ε/2
  let G (n : ℕ) (w : Ω) := max (r - F n w) 0
  have hg (n) : Integrable (G n) μ := ((integrable_const r).sub (hi n)).pos_part
  have hl : Tendsto (fun n => ∫ w, G n w ∂μ) atTop (𝓝 (∫ _ : Ω, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max (r-c) 0)
      (fun n => (hg n).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · filter_upwards [hc n] with w hw
      unfold G
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le_max (by linarith) le_rfl
    · filter_upwards [h] with w hw
      apply tendsto_const_nhds.congr'
      filter_upwards [hw _ (half_pos he)] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  rw [integral_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos he))] with n hn
  have e : (∫ w, r - F n w ∂μ) ≤ ∫ w, G n w ∂μ :=
    integral_mono ((integrable_const r).sub (hi n)) (hg n) (fun w => le_max_left _ _)
  rw [integral_sub (integrable_const r) (hi n)] at e
  simp only [integral_const,probReal_univ,one_smul] at e
  unfold r at e
  linarith

theorem refined_average (hi : ∀ n, Integrable (F n) μ) (hc : ∀ n, ∀ᵐ w ∂μ, c ≤ F n w)
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ w ∂μ, ∀ σ : ℕ → ℕ, StrictMono σ → ∃ τ : ℕ → ℕ, StrictMono τ ∧
        Lower (fun n => F (φ (ψ (σ (τ n)))) w) b) :
    Lower (fun n => ∫ w, F n w ∂μ) b := by
  apply refine_lower
  intro φ hφ
  obtain ⟨ψ,hψ,hw⟩ := h φ hφ
  exact ⟨ψ,hψ,lower_integral (fun n => hi (φ (ψ n))) (fun n => hc (φ (ψ n)))
    (hw.mono fun _ e => refine_lower e)⟩

theorem lower_telescope (h : Lower (fun n => x (n+1) - x n) b) :
    Lower (fun n => x n / n) b := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ (half_pos he))
  let c := x N - N * (b-ε/2)
  have hl (n : ℕ) (hn : N ≤ n) : c + n * (b-ε/2) ≤ x n := by
    induction n, hn using Nat.le_induction with
    | base => unfold c; linarith
    | succ n hn ih => push_cast; linarith [hN n hn]
  have ht : Tendsto (fun n : ℕ => c / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,
    ht.eventually (lt_mem_nhds (neg_lt_zero.mpr (half_pos he)))] with n hn hn' hh
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn'
  rw [le_div_iff₀ hp]
  have := (lt_div_iff₀ hp).mp hh
  linarith [hl n hn]

end Projection.Pressure
#print axioms Projection.Pressure.refine_lower
#print axioms Projection.Pressure.lower_integral
#print axioms Projection.Pressure.refined_average
#print axioms Projection.Pressure.lower_telescope
