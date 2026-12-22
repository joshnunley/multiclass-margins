import Pursuit.Sway
/-! **Consequences of the reweighting.** The mean log normalizer is the mean value at the root plus a
constant of the tree. Its distance from the value at the root is a fixed number, whatever the
energy. The common depth of two leaves drawn from the reweighted masses keeps its law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color Projection.Clock Projection.Observation
variable {X P U : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] {κ : Measure X} {b : X → ℝ} {k : ℕ} {s : Fin k → ℝ}
  {ρ : Measure U} [IsProbabilityMeasure ρ] {a : P → ℝ} {H : P × (Fin k → X) → U → ℝ}

/-- The log normalizer on leaves and states. -/
def Bush.press (c : Bush κ k s) (ρ : Measure U) (H : P × (Fin k → X) → U → ℝ) (ω : P × c.A) : ℝ :=
  Real.log (∫ z, Real.exp (c.energy H ω z) ∂c.base ρ)

/-- The mean log mass of the tree. -/
def Bush.lift (c : Bush κ k s) : ℝ := ∫ y, Real.log (c.mass y) ∂c.ν

/-- The mean size of the log mass of the tree. -/
def Bush.noise (c : Bush κ k s) : ℝ := ∫ y, |Real.log (c.mass y)| ∂c.ν

theorem Bush.log_mass_int (c : Bush κ k s) : Integrable (fun y => Real.log (c.mass y)) c.ν := c.moments.square.integrable (by norm_num)

theorem Bush.press_meas (c : Bush κ k s) (h : Load b a H) : Measurable (c.press ρ H) :=
  ((c.energy_meas h).exp.stronglyMeasurable.integral_prod_right (ν := c.base ρ)).measurable.log

omit [MeasurableSpace P] [IsProbabilityMeasure ρ] in
theorem Swayed.log {c : Bush κ k s} {v : ℝ} {ω : P × c.A} {y : c.B} (h : Swayed c ρ H v ω y) : c.press ρ H ω = v + Real.log (c.mass y) := by
  rw [Bush.press, h.sum, Real.log_mul (Real.exp_pos _).ne' h.pos.ne', Real.log_exp]

variable [IsProbabilityMeasure κ] {σ : Measure P} [IsProbabilityMeasure σ]

/-- The value at the root is integrable. -/
theorem root_int (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) (ha : Integrable a σ) : Integrable (root κ s ρ H) σ := by
  obtain ⟨C, hC⟩ := value_ok hb k s hs
  obtain ⟨m, e⟩ := hC (h.tame (ρ := ρ))
  exact (ha.add (integrable_const C)).mono' m.aestronglyMeasurable (Eventually.of_forall e)

/-- **The mean.** -/
theorem Bush.press_mean (c : Bush κ k s) (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) (ha : Integrable a σ) :
    Integrable (c.press ρ H) (σ.prod c.μ) ∧ ∫ ω, c.press ρ H ω ∂σ.prod c.μ = ∫ p, root κ s ρ H p ∂σ + c.lift := by
  obtain ⟨y, hy, hw⟩ := c.sway (ρ := ρ) hb h σ
  have e : c.press ρ H =ᵐ[σ.prod c.μ] fun ω => root κ s ρ H ω.1 + Real.log (c.mass (y ω)) := hw.mono fun ω h => h.log
  have i1 : Integrable (fun ω : P × c.A => root κ s ρ H ω.1) (σ.prod c.μ) := (root_int hb hs h ha).comp_fst c.μ
  have i2 : Integrable (fun ω => Real.log (c.mass (y ω))) (σ.prod c.μ) := hy.integrable_comp_of_integrable c.log_mass_int
  refine ⟨(i1.add i2).congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_add i1 i2, integral_fun_fst (f := root κ s ρ H), lift]
  congr 1
  · simp
  · rw [← hy.map_eq, integral_map hy.measurable.aemeasurable c.moments.meas.log.aestronglyMeasurable]

/-- **The distance from the value at the root.** -/
theorem Bush.press_dist (c : Bush κ k s) (hb : Light κ b) (h : Load b a H) :
    ∫ ω, |c.press ρ H ω - root κ s ρ H ω.1| ∂σ.prod c.μ = c.noise := by
  obtain ⟨y, hy, hw⟩ := c.sway (ρ := ρ) hb h σ
  rw [noise, ← hy.map_eq, integral_map hy.measurable.aemeasurable c.moments.meas.log.abs.aestronglyMeasurable]
  refine integral_congr_ae (hw.mono fun ω h => ?_)
  simp only [h.log, add_sub_cancel_left]

/-- **The common depth of two leaves drawn from the reweighted masses.** -/
theorem Bush.tilted_depth (c : Bush κ k s) (hb : Light κ b) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Load b a H)
    {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ ω, (((c.base ρ).tilted (c.energy H ω)).prod ((c.base ρ).tilted (c.energy H ω))) {z | code s (c.dist z.1.1 z.2.1) ∈ E} ∂σ.prod c.μ =
      uniform.map (round s) E := by
  obtain ⟨y, hy, hw⟩ := c.sway (ρ := ρ) hb h σ
  rw [← c.depth_law h0 h1 hm hE, ← hy.lintegral_comp (c.pair_meas _)]
  refine lintegral_congr_ae (hw.mono fun ω h => ?_)
  obtain ⟨π, hd, e⟩ := h.leaves
  set S : Set (c.J × c.J) := {z | code s (c.dist z.1 z.2) ∈ E} with hS
  have mS : MeasurableSet S := S.to_countable.measurableSet
  have pm : Measurable π := measurable_of_countable _
  have : IsProbabilityMeasure ((c.base ρ).tilted (c.energy H ω)) := by
    have : NeZero (c.base ρ) := ⟨fun h0 => by
      have := h.sum
      rw [h0, integral_zero_measure] at this
      exact (mul_pos (Real.exp_pos _) h.pos).ne this⟩
    exact isProbabilityMeasure_tilted h.int
  have : SFinite (c.leafLaw (y ω)) := by unfold leafLaw; infer_instance
  set τ : Measure (c.J × U) := (c.base ρ).tilted (c.energy H ω)
  change (τ.prod τ) (Prod.map Prod.fst Prod.fst ⁻¹' S) = _
  have q : (τ.prod τ) (Prod.map Prod.fst Prod.fst ⁻¹' S) = ((τ.map Prod.fst).prod (τ.map Prod.fst)) S := by
    rw [Measure.map_prod_map _ _ measurable_fst measurable_fst, Measure.map_apply (measurable_fst.prodMap measurable_fst) mS]
  rw [q, e, Measure.map_prod_map _ _ pm pm, Measure.map_apply (pm.prodMap pm) mS]
  congr 1
  ext z
  simp only [hS, mem_preimage, mem_ofPred_eq, Prod.map_fst, Prod.map_snd, hd]
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.press_mean
#print axioms Projection.Gibbs.Bush.press_dist
#print axioms Projection.Gibbs.Bush.tilted_depth
