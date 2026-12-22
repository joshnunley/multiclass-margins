import Pursuit.ClockArray
/-! Bounded continuous channel tests through a finite array decoder.
Continuity is relative to the feasible set of arrays, e.g. PSD data. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o : Old ι} {u : UniformGG} {p : Block ι} {m : ℕ} {b : ℕ → ℝ → ℝ}
    {K : Type} [TopologicalSpace K]

structure Readout (o : Old ι) (u : UniformGG) (p : Block ι) (m : ℕ)
    (b : ℕ → ℝ → ℝ) (K : Type) [TopologicalSpace K] where
  out : Panel ι m → K
  domain : Set (Panel ι m)
  cont : ContinuousOn out domain
  meas : ∀ h : K → ℝ, Continuous h → Measurable (h ∘ out)
  valid : ∀ᵐ w ∂u.σ, o.round u p m id w ∈ domain ∧
    ∀ n, o.round u p m (b n) w ∈ domain

theorem Readout.limit [CompactSpace K] (d : Readout o u p m b K)
    (r : Refine b) {h : K → ℝ} (hc : Continuous h) :
    Tendsto (fun n => ∫ w, h (d.out (o.round u p m (b n) w)) ∂u.σ)
      atTop (𝓝 (∫ w, h (d.out (o.finite p m w)) ∂o.μ)) := by
  have hm := d.meas h hc
  have e : (∫ w, h (d.out (o.finite p m w)) ∂o.μ) =
      ∫ w, h (d.out (o.round u p m id w)) ∂u.σ := by
    exact (integral_map (o.finite_meas p m).aemeasurable hm.aestronglyMeasurable).symm.trans
      ((congrArg (fun μ => ∫ w, (h ∘ d.out) w ∂μ) (o.synchronized u p m)).trans
        (integral_map (o.round_meas u p m measurable_id).aemeasurable hm.aestronglyMeasurable))
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  rw [e]
  apply tendsto_integral_of_dominated_convergence (fun _ => C)
  · exact fun n => (hm.comp (o.round_meas u p m (r.meas n))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => hC _ (mem_univ _)
  filter_upwards [o.refines u p m r,d.valid] with w hw hv
  have t : Tendsto (fun n => o.round u p m (b n) w) atTop (𝓝[d.domain] (o.round u p m id w)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hw,Eventually.of_forall hv.2⟩
  exact (hc.tendsto _).comp ((d.cont _ hv.1).tendsto.comp t)

end Projection.Clock
#print axioms Projection.Clock.Readout.limit
