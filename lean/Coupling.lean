import Transport
noncomputable section
namespace Multi.Transport
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω]

/-- One joint coupling at a realized sample, with a chosen row subset. -/
theorem coupling (μ : Measure Ω) (X : Ω → Entry) {M b ξ η T : ℝ}
    (valid : ∀ᵐ i ∂μ, (X i).Valid b)
    (hi : Integrable (fun i => (X i).cost) μ)
    (ht : Integrable (fun i => excess M (X i).size) μ)
    (hs : Integrable (fun i => (X i).selected) μ)
    (cost : (∫ i, (X i).cost ∂μ) ≤ ξ^2)
    (tail : (∫ i, excess M (X i).size ∂μ) ≤ T)
    (rows : (∫ i, (X i).selected ∂μ) ≤ η) :
    (∫ i, (X i).residual^2 ∂μ) ≤ factor M b*ξ^2 + 4*T ∧
    (∫ i, (X i).selected*(X i).y^2 ∂μ) ≤ 3*(1+factor M b)*ξ^2 + 15*T + 3*M^2*η := by
  have hf : 0 ≤ factor M b := by unfold factor; positivity
  constructor
  · have h : (∫ i, (X i).residual^2 ∂μ) ≤
        ∫ i, factor M b*(X i).cost + 4*excess M (X i).size ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all μ fun i => sq_nonneg _)
        ((hi.const_mul _).add (ht.const_mul _))
      filter_upwards [valid] with i h using h.bound M
    rw [integral_add (hi.const_mul _) (ht.const_mul _),integral_const_mul,integral_const_mul] at h
    linarith [mul_le_mul_of_nonneg_left cost hf]
  · have h : (∫ i, (X i).selected*(X i).y^2 ∂μ) ≤
        ∫ i, 3*(1+factor M b)*(X i).cost + 15*excess M (X i).size +
          3*M^2*(X i).selected ∂μ := by
      apply integral_mono_of_nonneg _ (((hi.const_mul _).add (ht.const_mul _)).add (hs.const_mul _))
      · filter_upwards [valid] with i h using h.rows M
      · filter_upwards [valid] with i h
        apply mul_nonneg _ (sq_nonneg _)
        rcases h.subset with e|e <;> linarith
    have hsum : Integrable (fun i => 3*(1+factor M b)*(X i).cost+15*excess M (X i).size) μ :=
      (hi.const_mul _).add (ht.const_mul _)
    rw [integral_add hsum (hs.const_mul _),integral_add (hi.const_mul _) (ht.const_mul _),
      integral_const_mul,integral_const_mul,integral_const_mul] at h
    linarith [mul_le_mul_of_nonneg_left cost hf,mul_le_mul_of_nonneg_left rows (sq_nonneg M)]

end Multi.Transport
#print axioms Multi.Transport.coupling
