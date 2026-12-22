import Pursuit.BushLaw
import Mathlib.MeasureTheory.Measure.Tilted
/-! **Reweighting the tree.** The leaves carry an extra state with an energy. After relabelling,
the reweighted masses are again the masses of a tree with the original law, times the exponential of
the value at the root. The common depths of drawn leaves keep their law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color Projection.Observation
variable {X P U : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] {κ : Measure X} {b : X → ℝ} {k : ℕ} {s : Fin k → ℝ}

/-- An energy of the state at a leaf, with growth like a sum of light functions of the marks. -/
structure Load (b : X → ℝ) {k : ℕ} (a : P → ℝ) (H : P × (Fin k → X) → U → ℝ) : Prop where
  meas : Measurable (Function.uncurry H)
  grow : ∀ p x u, |H (p, x) u| ≤ a p + ∑ i, b (x i)

/-- The log integral over the state at a leaf. -/
def pool (ρ : Measure U) (H : P × (Fin k → X) → U → ℝ) (z : P × (Fin k → X)) : ℝ := Real.log (∫ u, Real.exp (H z u) ∂ρ)

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {a : P → ℝ} {H : P × (Fin k → X) → U → ℝ}

theorem Load.at (h : Load b a H) (z : P × (Fin k → X)) : Measurable (H z) := h.meas.comp measurable_prodMk_left

theorem Load.int (h : Load b a H) (z : P × (Fin k → X)) : Integrable (fun u => Real.exp (H z u)) ρ := by
  refine Integrable.of_bound (h.at z).exp.aestronglyMeasurable (Real.exp (a z.1 + ∑ i, b (z.2 i))) (Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (h.grow _ _ _))

theorem Load.exp_pool (h : Load b a H) (z : P × (Fin k → X)) : Real.exp (pool ρ H z) = ∫ u, Real.exp (H z u) ∂ρ :=
  Real.exp_log (integral_exp_pos (h.int z))

theorem Load.tame (h : Load b a H) : Tame b a (pool ρ H) where
  meas := (h.meas.exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable.log
  grow p x := by
    set C := a p + ∑ i, b (x i)
    have e : ∫ u, Real.exp (H (p, x) u) ∂ρ ≤ Real.exp C := by
      have := integral_mono (h.int (ρ := ρ) (p, x)) (integrable_const (Real.exp C)) fun u => Real.exp_le_exp.mpr ((le_abs_self _).trans (h.grow p x u))
      simpa using this
    have e' : Real.exp (-C) ≤ ∫ u, Real.exp (H (p, x) u) ∂ρ := by
      have := integral_mono (integrable_const (Real.exp (-C))) (h.int (ρ := ρ) (p, x)) fun u => Real.exp_le_exp.mpr (abs_le.mp (h.grow p x u)).1
      simpa using this
    have q := Real.log_le_log (Real.exp_pos _) e'
    have q' := Real.log_le_log ((Real.exp_pos _).trans_le e') e
    rw [Real.log_exp] at q q'
    exact abs_le.mpr ⟨q, q'⟩

/-- The energy of a leaf and a state, with the mass of the leaf included. -/
def Bush.energy (c : Bush κ k s) (H : P × (Fin k → X) → U → ℝ) (ω : P × c.A) (z : c.J × U) : ℝ :=
  Real.log (c.w z.1 (c.forget ω.2)) + H (ω.1, c.br z.1 ω.2) z.2

theorem Bush.energy_meas (c : Bush κ k s) (h : Load b a H) : Measurable (Function.uncurry (c.energy H)) := by
  have m : Measurable fun q : c.J × ((P × c.A) × U) => Real.log (c.w q.1 (c.forget q.2.1.2)) + H (q.2.1.1, c.br q.1 q.2.1.2) q.2.2 :=
    measurable_from_prod_countable_right fun j => ((c.wm j).comp (c.proj.measurable.comp measurable_fst.snd)).log.add
      (h.meas.comp ((measurable_fst.fst.prodMk ((c.brm j).comp measurable_fst.snd)).prodMk measurable_snd))
  exact m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))

/-- The reference measure on leaves and states. -/
abbrev Bush.base (c : Bush κ k s) (ρ : Measure U) : Measure (c.J × U) := Measure.count.prod ρ

/-- What the reweighting does at one realization of the disorder. -/
structure Swayed (c : Bush κ k s) (ρ : Measure U) (H : P × (Fin k → X) → U → ℝ) (v : ℝ) (ω : P × c.A) (y : c.B) : Prop where
  int : Integrable (fun z => Real.exp (c.energy H ω z)) (c.base ρ)
  pos : 0 < c.mass y
  sum : ∫ z, Real.exp (c.energy H ω z) ∂c.base ρ = Real.exp v * c.mass y
  leaves : ∃ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) ∧ ((c.base ρ).tilted (c.energy H ω)).map Prod.fst = (c.leafLaw y).map π

/-- One leaf. -/
theorem Bush.one_leaf (c : Bush κ k s) (h : Load b a H) (ω : P × c.A) (j : c.J) :
    ∫ u, Real.exp (c.energy H ω (j, u)) ∂ρ = c.w j (c.forget ω.2) * Real.exp (pool ρ H (ω.1, c.br j ω.2)) := by
  rw [h.exp_pool, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [energy]
  rw [Real.exp_add, Real.exp_log (c.w0 _ _)]

theorem Bush.swayed (c : Bush κ k s) (h : Load b a H) (ω : P × c.A) (y : c.B) (v : ℝ) (hy : 0 < c.mass y) (ht : (∑' j, c.w j y) = c.mass y)
    (π : Equiv.Perm c.J) (hd : ∀ i j, c.dist (π i) (π j) = c.dist i j)
    (hw : ∀ i, c.w (π i) (c.forget ω.2) * Real.exp (pool ρ H (ω.1, c.br (π i) ω.2)) = Real.exp v * c.w i y) : Swayed c ρ H v ω y := by
  have sm : Summable fun i => Real.exp v * c.w i y := by
    refine Summable.mul_left _ ?_
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at ht
    exact hy.ne ht
  set g : c.J → ℝ := fun j => c.w j (c.forget ω.2) * Real.exp (pool ρ H (ω.1, c.br j ω.2)) with hg
  have gs : Summable g := by
    rw [← π.summable_iff]
    exact sm.congr fun i => (hw i).symm
  have gt : ∑' j, g j = Real.exp v * c.mass y := by
    rw [← π.tsum_eq, tsum_congr hw, tsum_mul_left, ht]
  have g0 (j) : 0 < g j := mul_pos (c.w0 _ _) (Real.exp_pos _)
  have gi : Integrable g Measure.count := integrable_count_iff.mpr gs.norm
  have em : Measurable (c.energy H ω) := (c.energy_meas h).comp measurable_prodMk_left
  have i1 : Integrable (fun z => Real.exp (c.energy H ω z)) (c.base ρ) := by
    refine (integrable_prod_iff em.exp.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun j => ?_, ?_⟩
    · refine ((h.int (ρ := ρ) (ω.1, c.br j ω.2)).const_mul (c.w j (c.forget ω.2))).congr (Eventually.of_forall fun u => ?_)
      simp only [energy]
      rw [Real.exp_add, Real.exp_log (c.w0 _ _)]
    · refine Integrable.congr (f := g) ?_ (Eventually.of_forall fun j => ?_)
      · exact gi
      · simp_rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact (c.one_leaf h ω j).symm
  have i2 : ∫ z, Real.exp (c.energy H ω z) ∂c.base ρ = Real.exp v * c.mass y := by
    rw [integral_prod _ i1, ← gt, integral_congr_ae (g := g) (Eventually.of_forall fun j => c.one_leaf h ω j), integral_countable gi]
    exact tsum_congr fun j => by rw [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  refine ⟨i1, hy, i2, π, hd, Measure.ext_of_singleton fun j => ?_⟩
  obtain ⟨i, rfl⟩ := π.surjective j
  have pm : Measurable π := measurable_of_countable _
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _), Measure.map_apply pm (measurableSet_singleton _),
    show π ⁻¹' {π i} = {i} by ext x; simp, c.leafLaw_single, tilted_apply_eq_ofReal_integral' _ (measurable_fst (measurableSet_singleton _)), i2, integral_div,
    show (Prod.fst ⁻¹' {π i} : Set (c.J × U)) = {π i} ×ˢ univ by ext x; simp, setIntegral_prod _ i1.integrableOn, integral_singleton]
  simp only [Measure.restrict_univ, c.one_leaf h ω, hw]
  congr 1
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- The value at the root. -/
def root (κ : Measure X) (s : Fin k → ℝ) (ρ : Measure U) (H : P × (Fin k → X) → U → ℝ) : P → ℝ := value κ k s (pool ρ H)

/-- **The reweighted tree.** -/
theorem Bush.sway [IsProbabilityMeasure κ] (c : Bush κ k s) (hb : Light κ b) (h : Load b a H) (σ : Measure P) [IsProbabilityMeasure σ] :
    ∃ y : P × c.A → c.B, MeasurePreserving y (σ.prod c.μ) c.ν ∧ ∀ᵐ ω ∂σ.prod c.μ, Swayed c ρ H (root κ s ρ H ω.1) ω (y ω) := by
  obtain ⟨d, h1, h2, h3, h4, h5, -, h7, -⟩ := c.run hb (h.tame (ρ := ρ))
  have eo : σ ⊗ₘ d.original = σ.prod c.μ := by
    rw [show d.original = Kernel.const P c.μ from Kernel.ext h1, Measure.compProd_const]
  have mp := (d.coupled σ).2
  have al := h7.joint σ
  rw [eo] at mp al
  rw [h2] at mp
  refine ⟨d.shifted, mp, ?_⟩
  filter_upwards [al, mp.quasiMeasurePreserving.ae c.moments.pos, mp.quasiMeasurePreserving.ae c.total] with ω ⟨π, hπ⟩ hy ht
  refine c.swayed h ω _ _ hy ht π hπ.level fun i => ?_
  have := hπ.weight i
  rw [h3, h5] at this
  simpa [leafValue, root] using this
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.sway
