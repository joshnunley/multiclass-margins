import Cone

/-! The scaling argument for one compatible pair, including the case of
a nonattained infimum. The compact sets are sublevels of the infimal
normalized cost of a *law*, not norm-compact balls of controls. -/
noncomputable section
namespace Multi
variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace L]

structure LawTest (A : Cone E) (t : ℝ) (L : Type*) [TopologicalSpace L] where
  law : E → L
  loss : L → ℝ
  nonneg : ∀ l, 0 ≤ loss l
  continuous : Continuous loss
  exactFit : ∀ D, A.fits t D ↔ loss (law D) = 0
  level : ℝ → Set L
  compact : ∀ b, IsCompact (level b)
  includeLaw : ∀ D b, ‖D‖^2 ≤ b → law D ∈ level b
  recover : ∀ b l, l ∈ level b → ∀ ε : ℝ, 0 < ε → ∃ D, law D=l ∧ ‖D‖^2 < b+ε

namespace LawTest
variable {A : Cone E} {t : ℝ} (T : LawTest A t L)

theorem away {b : ℝ} (hb : 0 ≤ b) (small : b < (A.trial.price t)^2) :
    ∃ η > 0, ∀ D, ‖D‖^2 ≤ b → η ≤ T.loss (T.law D) := by
  have h0 : T.law 0 ∈ T.level b := T.includeLaw 0 b (by simpa using hb)
  obtain ⟨l,hl,hl'⟩ := (T.compact b).exists_isMinOn ⟨_,h0⟩ T.continuous.continuousOn
  refine ⟨T.loss l,?_,fun D hD => hl' (T.includeLaw D b hD)⟩
  by_contra! h
  obtain ⟨D,hd,e⟩ := T.recover b l hl _ (sub_pos.mpr small)
  have hf := (T.exactFit D).mpr (by rw [hd]; exact le_antisymm h (T.nonneg _))
  have le := A.trial.entry (a:=‖D‖) (t:=t) ⟨D,hf,rfl⟩
  have nn : 0 ≤ A.trial.price t := A.trial.lower (A.trial.nonneg t)
  linarith [pow_le_pow_left₀ nn le 2]

/-- With a failed test one fixed positive price multiple forces a
strict negative reward uniformly over displacements. -/
theorem obstruction {δ : ℝ} (hd : 0 ≤ δ) (fail : δ < (A.trial.price t)^2) :
    ∃ rate > 0, ∃ ε > 0, ∀ D, ε ≤ T.loss (T.law D) + rate*(‖D‖^2-δ) := by
  let b := (δ+(A.trial.price t)^2)/2
  have hb : δ < b := by dsimp [b]; linarith
  obtain ⟨η,hη,h⟩ := T.away (hd.trans hb.le) (by dsimp [b]; linarith)
  let l := η / (2*(1+δ))
  have hl : 0 < l := by dsimp [l]; positivity
  have he : l*(2*(1+δ))=η := div_mul_cancel₀ _ (by positivity)
  refine ⟨l,hl,min (η/2) (l*(b-δ)),lt_min (by positivity) (mul_pos hl (by linarith)),?_⟩
  intro D
  rcases le_total (‖D‖^2) b with hD | hD
  · exact (min_le_left _ _).trans (by linarith [h D hD,mul_nonneg hl.le (sq_nonneg ‖D‖)])
  · have hh := mul_le_mul_of_nonneg_left hD hl.le
    exact (min_le_right _ _).trans (by linarith [T.nonneg (T.law D)])

theorem scaling {δ : ℝ} (hd : 0 ≤ δ) :
    (A.trial.price t)^2 ≤ δ ↔
    ∀ l : ℝ, 0 < l → ∀ ε > 0, ∃ D, T.loss (T.law D) + l*(‖D‖^2-δ) < ε := by
  constructor
  · intro h l hl ε he
    rw [Trial.squared] at h
    obtain ⟨_,⟨_,⟨D,hD,rfl⟩,rfl⟩,e⟩ := exists_lt_of_csInf_lt
      ((A.trial.feasible t).image (fun x : ℝ => x^2))
        (h.trans_lt (lt_add_of_pos_right _ (div_pos he hl)))
    refine ⟨D,?_⟩
    rw [(T.exactFit D).mp hD,zero_add,← lt_div_iff₀' hl]
    linarith
  · intro h
    by_contra! fail
    obtain ⟨l,hl,ε,he,bound⟩ := T.obstruction hd fail
    obtain ⟨D,bad⟩ := h l hl ε he
    exact bad.not_ge (bound D)

end LawTest
end Multi
#print axioms Multi.LawTest.away
#print axioms Multi.LawTest.obstruction
#print axioms Multi.LawTest.scaling
