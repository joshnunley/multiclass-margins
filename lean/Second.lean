import Completion
import Weight
/-! A second-moment witness need only yield nonvanishing success
probability because the unrestricted converse rules out even this. -/
noncomputable section
namespace Multi.Rare
open MeasureTheory

theorem second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W I : Ω → ℝ) (hW : Integrable W μ) (hI : Integrable I μ)
    (hW2 : Integrable (fun x => W x^2) μ)
    (mass : (∫ x, W x ∂μ)=1) {M : ℝ} (hM : 0 < M)
    (second : (∫ x, W x^2 ∂μ) ≤ M)
    (fit : ∀ᵐ x ∂μ, (W x=0 ∧ I x=0) ∨ I x=1) :
    1/M ≤ ∫ x, I x ∂μ := by
  have h : (∫ x, (2*M)*W x ∂μ) ≤ ∫ x, (M^2)*I x + W x^2 ∂μ := by
    apply integral_mono_ae (hW.const_mul _) ((hI.const_mul _).add hW2)
    filter_upwards [fit] with x hx
    change 2*M*W x ≤ M^2*I x+W x^2
    rcases hx with ⟨a,b⟩|c
    · simp [a,b]
    · rw [c]
      linarith [sq_nonneg (W x-M)]
  rw [integral_add (hI.const_mul _) hW2,integral_const_mul,integral_const_mul,mass] at h
  rw [div_le_iff₀ hM]
  apply le_of_mul_le_mul_left _ hM
  linarith

theorem capacity {d p A M : ℝ} (hd : 0 < d)
    (hA : 0 < A) (hM : 0 < M)
    (weak : ∀ ε > 0, d > p/A → ∃ q : ℝ, 1/M ≤ q ∧ q < ε) :
    A ≤ p/d := by
  rw [le_div_iff₀ hd]
  by_contra! bad
  obtain ⟨q,hq,e⟩ := weak _ (one_div_pos.mpr hM)
    ((div_lt_iff₀ hA).mpr (by linarith))
  exact e.not_ge hq

end Multi.Rare
#print axioms Multi.Rare.second_moment
#print axioms Multi.Rare.capacity
