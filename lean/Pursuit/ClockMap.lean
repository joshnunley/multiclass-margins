import Pursuit.ClockGG
/-! Apply the finite-array uniqueness theorem to a monotone readout of
the continuous clock. Flat readouts are allowed. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Clock
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {R : Ω → Table} {ν : Measure ℝ} {c : ℝ}

def apply (f : ℝ → ℝ) (R : Ω → Table) : Ω → Table := fun w i j => f (R w i j)
def entries {n : ℕ} (f : ℝ → ℝ) (A : Square n) : Square n := f ∘ A

theorem GG.map (h : GG μ R ν c) {f : ℝ → ℝ} (hf : Monotone f) :
    GG μ (apply f R) (ν.map f) (f c) := by
  have m (n : ℕ) : Measurable (entries (n:=n) f) :=
    measurable_pi_lambda _ fun i => hf.measurable.comp (measurable_pi_apply i)
  refine ⟨fun n => (m n).comp (h.meas n),?_,?_⟩
  · filter_upwards [h.similarity] with w hw
    refine ⟨fun i => congrArg f (hw.diag i),fun i j => congrArg f (hw.symm i j),?_⟩
    intro i j k
    exact hf.map_min.symm.trans_le (hf (hw.ultr i j k))
  intro n A hA i E hE
  change _ = sectionMass (μ.map (entries f ∘ panels R n)) A i E (ν.map f)
  rw [← Measure.map_map (m n) (h.meas n)]
  have e : sectionMass ((μ.map (panels R n)).map (entries f)) A i E (ν.map f) =
      sectionMass (μ.map (panels R n)) (entries f ⁻¹' A) i (f ⁻¹' E) ν := by
    unfold sectionMass
    rw [Measure.map_apply (m n) hA,Measure.map_apply hf.measurable hE]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hm : MeasurableSet {z : Square n | z (i,j) ∈ E} := measurable_pi_apply _ hE
    rw [Measure.map_apply (m n) (hA.inter hm)]
    rfl
  rw [e]
  exact h.insert n _ (m n hA) i _ (hf.measurable hE)

end Projection.Clock
#print axioms Projection.Clock.GG.map
