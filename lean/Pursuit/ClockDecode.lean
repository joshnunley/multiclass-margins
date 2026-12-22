import Pursuit.ClockPath
/-! Measurable decoding after clipping the scalar readout at its
diagonal. Clips occur only on a null set of off-diagonal samples. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] {ν : Measure (Block ι)}

omit [DecidableEq ι] in
theorem rank_meas : Measurable (rankValue (ι:=ι)) := by
  have h : Continuous (rankValue (ι:=ι)) :=
    ((Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional.comp continuous_fst).add
      continuous_snd
  exact h.measurable

namespace Coupled
variable (d : Coupled ν) {c : ℝ}

def pathAt (x : ℝ) : Block ι := (d.q x,d.ρ x)
def get (r : ℝ) := d.pathAt (index (score d.q d.ρ) r)
def scalar (c : ℝ) (x : ℝ) := if x < 1 then min c (rankValue (d.pathAt x)) else c

omit [BorelSpace (Mat ι)] in
theorem get_meas : Measurable d.get := d.law.measurable.comp (increasing _).measurable

theorem decode : ∀ᵐ x ∂ν, d.get (rankValue x) = x := by
  have m := measurableSet_eq_fun (d.get_meas.comp rank_meas) measurable_id
  have e : ∀ᵐ x ∂uniform.map d.pathAt, d.get (rankValue x) = x := by
    apply (ae_map_iff d.law.measurable.aemeasurable m).mpr
    filter_upwards [inside] with t ht
    have p := score_ok d.path (d.mono.monotoneOn _) d.right d.ancestry
    obtain ⟨hi,he⟩ := p.recover ht
    obtain ⟨a,b⟩ := score_separates (d.mono.monotoneOn _) d.ancestry hi ht he
    exact Prod.ext a b
  rw [show uniform.map d.pathAt = ν from d.law.map_eq] at e
  exact e

omit [BorelSpace (Mat ι)] in
theorem scalar_inc (c : ℝ) : Monotone (d.scalar c) := by
  intro x y h
  unfold scalar
  by_cases h₁ : y < 1
  · rw [if_pos h₁,if_pos (h.trans_lt h₁)]
    exact min_le_min le_rfl (rank_mono ⟨d.mono h,d.ordered h⟩)
  rw [if_neg h₁]
  split
  · exact min_le_left _ _
  exact le_rfl

omit [BorelSpace (Mat ι)] in
theorem scalar_at (hc : ∀ᵐ x ∂ν, rankValue x ≤ c) :
    d.scalar c =ᵐ[uniform] rankValue ∘ d.pathAt := by
  filter_upwards [inside,d.law.quasiMeasurePreserving.ae hc] with t ht hr
  exact (if_pos ht.2).trans (min_eq_right hr)

theorem scalar_map (hc : ∀ᵐ x ∂ν, rankValue x ≤ c) :
    uniform.map (d.scalar c) = ν.map rankValue := by
  rw [Measure.map_congr (d.scalar_at hc), ← Measure.map_map rank_meas
    (show Measurable d.pathAt from d.law.measurable)]
  exact congrArg (Measure.map rankValue) d.law.map_eq

end Coupled
end Projection.Clock
#print axioms Projection.Clock.Coupled.decode
#print axioms Projection.Clock.Coupled.scalar_inc
#print axioms Projection.Clock.Coupled.scalar_map
