import Pursuit.ClockGG
/-! The disintegrated insertion identity is needed only for closed upper
tails. They determine the two finite measures in the full GG identity. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Clock.Sign
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {R : Ω → Table} {ν : Measure ℝ} [IsProbabilityMeasure ν] {c : ℝ} {n : ℕ}

def tailRule (μ : Measure Ω) (R : Ω → Table) (ν : Measure ℝ) (x : ℝ) : Prop :=
  ∀ n (A : Set (Square n)), MeasurableSet A → ∀ (i : Fin n),
    (n:ℝ) * μ.real {w | panels R n w ∈ A ∧ x ≤ R w i n} =
      μ.real (panels R n ⁻¹' A) * ν.real (Ici x) +
      ∑ j : Fin n, if i = j then 0 else μ.real {w | panels R n w ∈ A ∧ x ≤ R w i j}

theorem measurable_edge (h : ∀ n, Measurable (panels R n)) (i j : ℕ) :
    Measurable (fun w => R w i j) :=
  (measurable_pi_apply ((⟨i,by omega⟩,⟨j,by omega⟩) : Fin (i+j+1) × Fin (i+j+1))).comp (h _)

theorem tails_gg (h : ∀ n, Measurable (panels R n)) (k : ∀ᵐ w ∂μ, Similarity (R w) c)
    (r : ∀ x, tailRule μ R ν x) : GG μ R ν c := by
  refine ⟨h,k,?_⟩
  intro n A hA i E hE
  let U := (μ.restrict (panels R n ⁻¹' A))
  let left : Measure ℝ := n • (U.map (fun w => R w i n))
  let right := (μ (panels R n ⁻¹' A)) • ν +
    ∑ j : Fin n, if i = j then (0 : Measure ℝ) else U.map (fun w => R w i j)
  have l (B : Set ℝ) (b : MeasurableSet B) : left B =
      (n:ℝ≥0∞) * μ {w | panels R n w ∈ A ∧ R w i n ∈ B} := by
    unfold left U
    rw [Measure.smul_apply,Measure.map_apply (measurable_edge h _ _) b,
      Measure.restrict_apply (measurable_edge h _ _ b),inter_comm,nsmul_eq_mul]
    rfl
  have p (B : Set ℝ) (b : MeasurableSet B) : right B =
      μ (panels R n ⁻¹' A) * ν B +
      ∑ j : Fin n, if i = j then 0 else μ {w | panels R n w ∈ A ∧ R w i j ∈ B} := by
    unfold right U
    rw [Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.finsetSum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    split
    · rfl
    rw [Measure.map_apply (measurable_edge h _ _) b,Measure.restrict_apply
      (measurable_edge h _ _ b),inter_comm]
    rfl
  have q : left = right := by
    apply Measure.ext_of_Ici
    intro x
    rw [l _ measurableSet_Ici,p _ measurableSet_Ici]
    have e (j : Fin n) (_ : j ∈ Finset.univ) :
        (if i = j then 0 else μ {w | panels R n w ∈ A ∧ R w i j ∈ Ici x}) ≠ ⊤ := by
      split <;> simp [measure_ne_top]
    have a := ENNReal.mul_ne_top (measure_ne_top μ (panels R n ⁻¹' A)) (measure_ne_top ν (Ici x))
    apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _))
      (ENNReal.add_ne_top.mpr ⟨a,ENNReal.sum_ne_top.mpr e⟩)).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,
      ENNReal.toReal_add a (ENNReal.sum_ne_top.mpr e),ENNReal.toReal_mul,ENNReal.toReal_sum e]
    simpa [apply_ite ENNReal.toReal,measureReal_def] using r x n A hA i
  rw [← l E hE,q,p E hE,sectionMass,Measure.map_apply (h _) hA]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have e : MeasurableSet {z : Square n | z (i,j) ∈ E} := measurable_pi_apply _ hE
  rw [Measure.map_apply (h _) (hA.inter e)]
  rfl

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.tails_gg
