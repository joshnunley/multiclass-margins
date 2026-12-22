import Pursuit.RankRotate
/-! A single auxiliary process with diffuse uniform marks at parameter s
gives conditional iid marks for *every* standard Borel marked process
at s. In particular a mark can include a full child tree. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {s : ℝ}
    {κ : Measure A} {ν : Measure B} [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    {μ : Measure (Cloud A)}

structure Source (s : ℝ) where
  χ : Measure (Cloud Circle)
  [prob : IsProbabilityMeasure χ]
  proc : Process s Haar χ

attribute [instance] Source.prob

def copies (g : A → B) (z : ℕ → A) (i : ℕ) := g (z i)

theorem copies_mp {g : A → B} (h : MeasurePreserving g κ ν) :
    MeasurePreserving (copies g) (seq κ) (seq ν) := by
  refine ⟨measurable_pi_lambda _ fun i => h.measurable.comp (measurable_pi_apply i),?_⟩
  exact (Measure.infinitePi_map_pi (fun _ : ℕ => κ) (f:=fun _ => g)
    (fun _ => h.measurable)).trans (by rw [h.map_eq])

variable [StandardBorelSpace A] [Nonempty A]
theorem independent (d : Source s) (hs : 0 < s) (hp : Process s κ μ) :
    MeasurePreserving unpack μ ((d.χ.map logs).prod (seq κ)) := by
  obtain ⟨g,hg⟩ := realizes κ
  have m := tree_projection hs d.proc hp hg
  have e := ((MeasurePreserving.id (d.χ.map logs)).prod (copies_mp hg)).comp (separated hs d.proc)
  refine ⟨unpack_meas,?_⟩
  rw [← m.map_eq,Measure.map_map unpack_meas m.measurable]
  exact e.map_eq

theorem logs_law (d : Source s) (hs : 0 < s) (hp : Process s κ μ) :
    μ.map logs = d.χ.map logs := by
  obtain ⟨g,hg⟩ := realizes κ
  have m := tree_projection hs d.proc hp hg
  rw [← m.map_eq,Measure.map_map (show Measurable (logs (A:=A)) from unpack_meas.fst) m.measurable]
  rfl

theorem product (d : Source s) (hs : 0 < s) (hp : Process s κ μ) :
    MeasurePreserving unpack μ ((μ.map logs).prod (seq κ)) := by
  rw [logs_law d hs hp]
  exact independent d hs hp

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.independent
#print axioms Projection.Cascade.Rank.logs_law
#print axioms Projection.Cascade.Rank.product
