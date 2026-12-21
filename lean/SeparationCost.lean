import Second
import Rare

/-! Assemble the strict separation at a fixed negative margin.
A sample is any of the large dimensions in the second moment proof.
Its moment hypotheses are required separately. -/
noncomputable section
namespace Multi.Rare
open MeasureTheory
structure Sample (M : ℝ) where
  Ω : Type
  measurable : MeasurableSpace Ω
  μ : @Measure Ω measurable
  W : Ω → ℝ
  I : Ω → ℝ
  intW : letI := measurable; Integrable W μ
  intI : letI := measurable; Integrable I μ
  square : letI := measurable; Integrable (fun x => W x^2) μ
  mean : letI := measurable; (∫ x, W x ∂μ)=1
  bounded : letI := measurable; (∫ x, W x^2 ∂μ) ≤ M
  supported : letI := measurable; ∀ᵐ x ∂μ, (W x=0 ∧ I x=0) ∨ I x=1

def Sample.success {M : ℝ} (s : Sample M) :=
  letI := s.measurable
  ∫ x, s.I x ∂s.μ

theorem comparison {p d A M a b k t : ℝ}
    {S K E : Type*} [Nonempty S] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : Game S K)
    (ha : 0 < a) (hb : 0 ≤ b) (hk : 0 < k)
    (hd : 0 < d) (hp : 0 < p) (hA : 0 < A) (hM : 0 < M)
    (large : 18*k < A*b^2)
    (converse : ∀ ε > 0, d > p/A → ∃ s : Sample M, s.success < ε)
    (tests : ∀ s, ∃ i, Detects E (p/k) b a (G.test s i) t) :
    A ≤ p/d ∧ d < G.threshold t := by
  have h : A ≤ p/d := by
    apply capacity hd hA hM
    intro ε he fail
    obtain ⟨s,hs⟩ := converse ε he fail
    let := s.measurable
    exact ⟨s.success,second_moment s.μ s.W s.I s.intW s.intI s.square s.mean hM
      s.bounded s.supported,hs⟩
  have lower := all_schedules G (div_pos hp hk).le hb ha tests
  have h1 := (le_div_iff₀ hd).mp h
  have h2 : d < b^2*(p/k)/18 := by
    field_simp
    linarith [mul_lt_mul_of_pos_right large hd,mul_le_mul_of_nonneg_left h1 (sq_nonneg b)]
  exact ⟨h,h2.trans_le lower⟩

end Multi.Rare
#print axioms Multi.Rare.comparison
