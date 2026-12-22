import Pursuit.ClockMap
import Pursuit.ClockDecode
/-! Recover the full finite law, with one common clock for every
off-diagonal pair. There is no continuity assumption in the clock. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] {ν : Measure (Block ι)} {c : ℝ}
    {Ω Ψ : Type} [MeasurableSpace Ω] [MeasurableSpace Ψ]
    {μ : Measure Ω} {σ : Measure Ψ} [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    {R : Ω → ℕ → ℕ → Block ι} {V : Ψ → Table}

def scored (R : Ω → ℕ → ℕ → Block ι) (c : ℝ) : Ω → Table :=
  fun w i j => if i = j then c else rankValue (R w i j)

def mask (R : Ω → ℕ → ℕ → Block ι) (p : Block ι) (n : ℕ) (w : Ω) (z : Fin n × Fin n) :=
  if z.1 = z.2 then p else R w z.1 z.2

namespace Coupled
variable (d : Coupled ν)

def paint {n : ℕ} (p : Block ι) (a : Square n) (z : Fin n × Fin n) :=
  if z.1 = z.2 then p else d.get (a z)

omit [BorelSpace (Mat ι)] in
theorem paint_meas {n : ℕ} (p : Block ι) : Measurable (d.paint (n:=n) p) := by
  apply measurable_pi_iff.mpr
  intro z
  simp only [paint]
  by_cases h : z.1 = z.2
  · simp [h]
  simpa [h,Function.comp_def] using d.get_meas.comp (measurable_pi_apply (X:=fun _ : Fin n × Fin n => ℝ) z)

theorem law_eq (h : ∀ i j : ℕ, i ≠ j → MeasurePreserving (fun w => R w i j) μ ν)
    (k : ∀ i j : ℕ, i ≠ j → MeasurePreserving (fun w => V w i j) σ uniform)
    (hs : GG μ (scored R c) (ν.map rankValue) c)
    (hg : GG σ V uniform 1) (hc : ∀ᵐ x ∂ν, rankValue x ≤ c) (p : Block ι) (n : ℕ) :
    μ.map (mask R p (n+1)) =
      σ.map (mask (fun w i j => d.pathAt (V w i j)) p (n+1)) := by
  have hv := hg.map (d.scalar_inc c)
  rw [d.scalar_map hc,show d.scalar c 1 = c by simp [scalar]] at hv
  have e := congrArg (Measure.map (d.paint (n:=n+1) p)) (hs.unique hv n)
  rw [Measure.map_map (d.paint_meas p) (hs.meas _),
    Measure.map_map (d.paint_meas p) (hv.meas _)] at e
  refine Eq.trans (Measure.map_congr ?_) (e.trans (Measure.map_congr ?_))
  · have a : ∀ᵐ w ∂μ, ∀ i j : ℕ, i ≠ j → d.get (rankValue (R w i j)) = R w i j := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      by_cases eq : i = j
      · simp [eq]
      exact ((h i j eq).quasiMeasurePreserving.ae d.decode).mono fun _ t _ => t
    filter_upwards [a] with w hw
    funext z
    by_cases l : z.1 = z.2
    · simp [mask,paint,l]
    have li : z.1.val ≠ z.2.val := fun m => l (Fin.ext m)
    simp [mask,paint,l,panels,cut,scored,li,hw _ _ li]
  have r : ∀ᵐ x ∂uniform, d.get (d.scalar c x) = d.pathAt x := by
    filter_upwards [d.scalar_at hc,d.law.quasiMeasurePreserving.ae d.decode] with x hx he
    exact (congrArg d.get hx).trans he
  have a : ∀ᵐ w ∂σ, ∀ i j : ℕ, i ≠ j → d.get (d.scalar c (V w i j)) = d.pathAt (V w i j) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases eq : i = j
    · simp [eq]
    exact ((k i j eq).quasiMeasurePreserving.ae r).mono fun _ t _ => t
  filter_upwards [a] with w hw
  funext z
  by_cases l : z.1 = z.2
  · simp [mask,paint,l]
  have li : z.1.val ≠ z.2.val := fun m => l (Fin.ext m)
  simp [mask,paint,l,panels,cut,apply,hw _ _ li]

end Coupled
end Projection.Clock
#print axioms Projection.Clock.Coupled.paint_meas
#print axioms Projection.Clock.Coupled.law_eq
