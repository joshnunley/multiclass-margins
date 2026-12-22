import Pursuit.Sway
/-! **All Gaussian inputs of a tree as one field.** The marks at the root and along the branches form
one Gaussian vector. A direction chooses a leaf and one coefficient vector for each level. Moving in
that direction changes the marks at another leaf on the common part of the two branches. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {P₀ : Type} [MeasurableSpace P₀]

/-- The standard Gaussian law of the marks. -/
abbrev gauss (ι : Type) [Fintype ι] : Measure (ι → ℝ) := Measure.pi fun _ => gaussianReal 0 1

/-- The coefficients of a direction, from the root to the leaf. -/
abbrev Coef (ι : Type) (k : ℕ) := Fin (k + 1) → ι → ℝ

/-- The marks from the root to the leaf. -/
def marks (c : Bush (gauss ι) k s) (ω : (P₀ × (ι → ℝ)) × c.A) (j : c.J) : Coef ι k := Fin.cons ω.1.2 (c.br j ω.2)

/-- The inner product of two directions on the common part of two branches. -/
def meet (d : ℕ) (t u : Coef ι k) : ℝ := ∑ m : Fin (k + 1), if (m:ℕ) ≤ d then ∑ i, t m i * u m i else 0

/-- The Gaussian field of all marks. -/
structure Whole (σ : Measure P₀) (c : Bush (gauss ι) k s) (ψ : Field ((P₀ × (ι → ℝ)) × c.A) (c.J × Coef ι k)) : Prop where
  law : ψ.P = (σ.prod (gauss ι)).prod c.μ
  g : ∀ ω j t, ψ.g ω (j, t) = ∑ m, ∑ i, t m i * marks c ω j m i
  size : ∀ j t, ψ.size (j, t) = ∑ m, ∑ i, t m i ^ 2
  fst : ∀ ε u ω, (ψ.move ε u ω).1.1 = ω.1.1
  fix : ∀ ε u ω, c.forget (ψ.move ε u ω).2 = c.forget ω.2
  move : ∀ ε j t ω j' m i, marks c (ψ.move ε (j, t) ω) j' m i = marks c ω j' m i + if (m:ℕ) ≤ c.dist j j' then ε * t m i else 0

theorem Bush.exists_whole (c : Bush (gauss ι) k s) (σ : Measure P₀) [IsProbabilityMeasure σ] : ∃ ψ, Whole σ c ψ := by
  obtain ⟨φ, h⟩ := c.grow (Field.pi ι Field.one) rfl
  let τ : c.J × Coef ι k → (Unit × (ι → ℝ)) × (c.J × (Fin k → ι → ℝ)) := fun u => (((), u.2 0), (u.1, Fin.tail u.2))
  have hτ : Measurable τ := (measurable_const.prodMk ((measurable_pi_apply 0).comp measurable_snd)).prodMk
    (measurable_fst.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd))
  refine ⟨(((Field.zero σ Unit).prod (Field.pi ι Field.one)).prod φ).pull hτ, ?_, fun ω j t => ?_, fun j t => ?_, fun _ _ _ => rfl, fun ε u ω => h.fix _ _ _, fun ε j t ω j' m i => ?_⟩
  · change (σ.prod (gauss ι)).prod φ.P = _
    rw [h.law]
  · change (0 + ∑ i, t 0 i * ω.1.2 i) + φ.g ω.2 (j, Fin.tail t) = _
    rw [h.g, Fin.sum_univ_succ, zero_add]
    rfl
  · change (0 + ∑ i, t 0 i ^ 2) + φ.size (j, Fin.tail t) = _
    rw [h.size, Fin.sum_univ_succ, zero_add]
    rfl
  · refine Fin.cases ?_ (fun l => ?_) m
    · change ω.1.2 i + ε * t 0 i = ω.1.2 i + _
      simp
    · change c.br j' (φ.move ε (j, Fin.tail t) ω.2) l i = c.br j' ω.2 l i + _
      rw [h.move]
      simp only [Fin.val_succ, Nat.succ_le_iff]
      split_ifs
      · rfl
      · rw [add_zero]

namespace Whole
variable {σ : Measure P₀} {c : Bush (gauss ι) k s} {ψ : Field ((P₀ × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (h : Whole σ c ψ)
include h

/-- **The covariance of the field.** -/
theorem add (ε : ℝ) (j : c.J) (t : Coef ι k) (ω : (P₀ × (ι → ℝ)) × c.A) (j' : c.J) (u : Coef ι k) :
    ψ.g (ψ.move ε (j, t) ω) (j', u) = ψ.g ω (j', u) + ε * meet (c.dist j j') t u := by
  rw [h.g, h.g, meet, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [h.move]
  split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp
end Whole

theorem meet_meas (c : Bush (gauss ι) k s) : Measurable fun q : (c.J × Coef ι k) × (c.J × Coef ι k) => meet (c.dist q.1.1 q.2.1) q.1.2 q.2.2 := by
  have h : Measurable fun q : (c.J × c.J) × (Coef ι k × Coef ι k) => meet (c.dist q.1.1 q.1.2) q.2.1 q.2.2 :=
    measurable_from_prod_countable_right fun z => by
      refine Finset.measurable_fun_sum _ fun m _ => ?_
      by_cases hm : (m:ℕ) ≤ c.dist z.1 z.2
      · simp only [hm, if_true]; fun_prop
      · simp only [hm, if_false]; exact measurable_const
  exact h.comp ((measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk measurable_snd.snd))
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.exists_whole
#print axioms Projection.Gibbs.Whole.add
