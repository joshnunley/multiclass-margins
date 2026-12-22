import Pursuit.ClockMaximum
import Pursuit.ClockBoxes
/-! Finite-array uniqueness by the threshold recursion. GG is used
only for one edge threshold against an old-array event at each step. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Clock
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
  {R : Ω → Table} {R' : Ω' → Table} {ν : Measure ℝ} {c : ℝ} {n : ℕ}

def panels (R : Ω → Table) (n : ℕ) := (cut n) ∘ R

def sectionMass (μ₀ : Measure (Square n)) (A : Set (Square n)) (i : Fin n) (E : Set ℝ)
    (ν : Measure ℝ) := μ₀ A * ν E +
  ∑ j : Fin n, if i = j then 0 else μ₀ (A ∩ {z | z (i,j) ∈ E})

structure GG (μ : Measure Ω) (R : Ω → Table) (ν : Measure ℝ) (c : ℝ) : Prop where
  meas : ∀ n, Measurable (panels R n)
  similarity : ∀ᵐ w ∂μ, Similarity (R w) c
  insert : ∀ n (A : Set (Square n)), MeasurableSet A → ∀ (i : Fin n) (E : Set ℝ), MeasurableSet E →
    (n:ℝ≥0∞) * μ {w | panels R n w ∈ A ∧ R w i n ∈ E} =
      sectionMass (μ.map (panels R n)) A i E ν

omit [IsProbabilityMeasure μ] in
theorem GG.next (h : GG μ R ν c) (b : Square (n+1)) (i : Fin n)
    (hm : ∀ j, need b j ≤ need b i) :
    (n:ℝ≥0∞) * μ.map (panels R (n+1)) (Ici b) =
      sectionMass (μ.map (panels R n)) (kept b c i) i (Ici (need b i)) ν := by
  rw [Measure.map_apply (h.meas _) measurableSet_Ici, ← h.insert n _ (kept_meas b c i) i _ measurableSet_Ici]
  exact congrArg ((n:ℝ≥0∞) * ·) (measure_congr
    (h.similarity.mono fun _ hw => propext (hw.largest b i hm)))

theorem GG.unique (h : GG μ R ν c) (k : GG μ' R' ν c) (n : ℕ) :
    μ.map (panels R (n+1)) = μ'.map (panels R' (n+1)) := by
  induction n with
  | zero =>
    have e {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {R : Ω → Table} (a : GG μ R ν c) :
        μ.map (panels R 1) = Measure.dirac (fun _ : Fin 1 × Fin 1 => c) := by
      have p : panels R 1 =ᵐ[μ] fun _ _ => c := by
        filter_upwards [a.similarity] with w hw
        funext z
        change R w z.1.val z.2.val = c
        rw [Subsingleton.elim z.1 z.2,hw.diag]
      rw [Measure.map_congr p,Measure.map_const,measure_univ,one_smul]
    exact (e h).trans (e k).symm
  | succ n ih =>
    apply boxes
    intro b
    obtain ⟨i,_,hm⟩ := Finset.exists_max_image Finset.univ (need b) Finset.univ_nonempty
    have e : ∀ j, need b j ≤ need b i := fun j => hm j (Finset.mem_univ j)
    apply (ENNReal.mul_right_inj (a:=((n+1:ℕ):ℝ≥0∞)) (by simp) (by simp)).mp
    rw [h.next b i e,k.next b i e,ih]

end Projection.Clock
#print axioms Projection.Clock.GG.next
#print axioms Projection.Clock.GG.unique
