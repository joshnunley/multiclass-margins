import Pursuit.SeriesTree
import Pursuit.ClockTangent
/-! **Limits along trees that get finer.** When the errors of all perturbations tend to zero and the
tree overlap tends to a uniform variable, the overlap arrays have a limit along a subsequence. In
the limit the matrix overlap is an increasing function of the tree overlap, and the tree overlaps of
three replicas have the law of the clock. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

variable {r : Type} [Fintype r] [DecidableEq r] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- The tree overlap of two replicas. -/
def age (i j : ℕ) (R : Sheet (Block r)) : ℝ := (R i j).2

omit [Fintype r] [DecidableEq r] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
theorem age_meas (i j : ℕ) : Measurable (age (r := r) i j) := measurable_snd.comp (at_meas i j)

/-- **The limit of a sequence of overlap arrays.** -/
structure Track (m : ℕ → ProbabilityMeasure (Sheet (Block r))) (μ : ProbabilityMeasure (Sheet (Block r))) (q : ℝ → Mat r) : Prop where
  lim : Tendsto m atTop (𝓝 μ)
  path : Path q
  mono : Monotone q
  right : Right q
  pos : ∀ x, 0 ≤ q x
  cap : ∀ x, q x ≤ 1
  edge : ∀ i j : ℕ, i ≠ j → ∀ᵐ R ∂(μ : Measure (Sheet (Block r))), (R i j).1 = q (age i j R)
  clock : ∀ i j : ℕ, i ≠ j → MeasurePreserving (age (r := r) i j) (μ : Measure (Sheet (Block r))) uniform
  tri : Triangle (μ : Measure (Sheet (Block r))) (age 0 1) (age 0 2) (age 1 2)

theorem score_id : Score fun x : ℝ => x := ⟨measurable_id, fun _ _ _ _ h => h, fun _ _ => continuousWithinAt_id⟩

omit [Fintype r] [DecidableEq r] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
/-- Laws of approximations of a uniform variable. -/
theorem unif_law {b : ℕ → ℝ → ℝ} (hb : Refine b) (f : ℝ →ᵇ ℝ) : Tendsto (fun n => ∫ x, f (b n x) ∂uniform) atTop (𝓝 (∫ x, f x ∂uniform)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => (f.continuous.measurable.comp (hb.meas n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun x => f.norm_coe_le_norm _) ?_
  filter_upwards [inside] with x hx
  exact (f.continuous.tendsto _).comp (hb.shrink x hx)

theorem PairRule.push {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Ω} {ν : Measure X} {s u : Ω → X} (h : PairRule μ ν s u) {f : X → Y} (hf : Measurable f) :
    PairRule μ (ν.map f) (fun w => f (s w)) fun w => f (u w) := by
  refine ⟨hf.comp h.first, hf.comp h.next, fun A B hA hB => ?_⟩
  rw [Measure.map_apply hf hA, Measure.map_apply hf hB, Measure.map_apply hf (hA.inter hB)]
  exact h.rect _ _ (hf hA) (hf hB)

theorem PairRule.congr {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X} {s u s' u' : Ω → X} (h : PairRule μ ν s u) (ms : Measurable s') (mu : Measurable u')
    (es : s' =ᵐ[μ] s) (eu : u' =ᵐ[μ] u) : PairRule μ ν s' u' := by
  refine ⟨ms, mu, fun A B hA hB => ?_⟩
  rw [← h.rect A B hA hB]
  congr 1
  refine measure_congr ?_
  filter_upwards [es, eu] with w a b
  change (s' w ∈ A ∧ u' w ∈ B) = (s w ∈ A ∧ u w ∈ B)
  rw [a, b]

theorem PairRule.compose {Ω Ω' X : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure X} {s u : Ω → X} (h : PairRule μ ν s u) {T : Ω' → Ω}
    (hT : MeasurePreserving T μ' μ) : PairRule μ' ν (fun w => s (T w)) fun w => u (T w) := by
  refine ⟨h.first.comp hT.measurable, h.next.comp hT.measurable, fun A B hA hB => ?_⟩
  rw [← h.rect A B hA hB]
  congr 1
  exact hT.measure_preimage ((h.first hA).inter (h.next hB)).nullMeasurableSet

variable {m : ℕ → ProbabilityMeasure (Sheet (Block r))}

/-- **Existence of the limit.** -/
theorem exists_track (hs : ∀ n, Shape (m n : Measure (Sheet (Block r))))
    (H : ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ), Tendsto (fun k => defect (m k : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0))
    {b : ℕ → ℝ → ℝ} (hb : Refine b) (ht : ∀ n, (m n : Measure (Sheet (Block r))).map (age 0 1) = uniform.map (b n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ q, Track (m ∘ φ) μ q := by
  obtain ⟨μ, φ, hφ, t⟩ := compact hs
  have sy : Sync (μ : Measure (Sheet (Block r))) := Sync.limit t (fun k => hs _) fun l n i f => (H l n i f).comp hφ.tendsto_atTop
  have c1 : Continuous fun R : Sheet (Block r) => (R 0 1).2 := continuous_snd.comp ((continuous_apply 1).comp (continuous_apply 0))
  -- the law of the tree overlap
  have hu : (edge (μ : Measure (Sheet (Block r)))).map Prod.snd = uniform := by
    rw [Bulk.edge, Measure.map_map measurable_snd (at_meas 0 1)]
    have pm : IsProbabilityMeasure ((μ : Measure (Sheet (Block r))).map (Prod.snd ∘ fun R => R 0 1)) := Measure.isProbabilityMeasure_map (age_meas 0 1).aemeasurable
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
    have a := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp t) (f.compContinuous ⟨_, c1⟩)
    have e (n : ℕ) : ∫ R, (f.compContinuous ⟨_, c1⟩) R ∂((m ∘ φ) n : Measure (Sheet (Block r))) = ∫ x, f (b (φ n) x) ∂uniform := by
      have i1 := integral_map (μ := (m (φ n) : Measure (Sheet (Block r)))) (age_meas 0 1).aemeasurable f.continuous.measurable.aestronglyMeasurable
      rw [ht, integral_map (hb.meas _).aemeasurable f.continuous.measurable.aestronglyMeasurable] at i1
      exact i1.symm
    simp only [e] at a
    have u := tendsto_nhds_unique a ((unif_law hb f).comp hφ.tendsto_atTop)
    exact (integral_map (age_meas 0 1).aemeasurable f.continuous.measurable.aestronglyMeasurable).trans u
  let d : Coupled (edge (μ : Measure (Sheet (Block r)))) := sy.old.result
  have hd : EqOn d.ρ (fun x => x) (Ico 0 1) := d.fixed score_id (by rw [hu]; exact Measure.map_id.symm)
  have mq : Measurable d.q := d.path.meas.measurable
  have ed : ∀ᵐ z ∂edge (μ : Measure (Sheet (Block r))), z.1 = d.q z.2 := by
    have mE : MeasurableSet {z : Block r | z.1 = d.q z.2} := measurableSet_eq_fun measurable_fst (mq.comp measurable_snd)
    have a : ∀ᵐ z ∂uniform.map fun x => (d.q x, d.ρ x), z.1 = d.q z.2 := by
      refine (ae_map_iff d.law.measurable.aemeasurable mE).mpr ?_
      filter_upwards [inside] with x hx
      rw [hd hx]
    have g (ν' : Measure (Block r)) (e : uniform.map (fun x => (d.q x, d.ρ x)) = ν') : ∀ᵐ z ∂ν', z.1 = d.q z.2 := by rw [← e]; exact a
    exact g _ d.law.map_eq
  have ck (i j : ℕ) (hij : i ≠ j) : MeasurePreserving (age (r := r) i j) (μ : Measure (Sheet (Block r))) uniform := by
    have a : MeasurePreserving (Prod.snd : Block r → ℝ) (edge (μ : Measure (Sheet (Block r)))) uniform := ⟨measurable_snd, hu⟩
    exact a.comp (sy.edges hij)
  have p1 : PairRule (μ : Measure (Sheet (Block r))) uniform (age 0 1) (age 0 2) := by
    have a := PairRule.push sy.pair (measurable_snd : Measurable (Prod.snd : Block r → ℝ))
    rw [hu] at a
    exact a
  have p2 : PairRule (μ : Measure (Sheet (Block r))) uniform (age 0 1) (age 1 2) := by
    have a := PairRule.compose p1 (sy.perm (Equiv.swap 0 1))
    refine PairRule.congr a (age_meas _ _) (age_meas _ _) ?_ ?_
    · filter_upwards [sy.tree] with R hR
      change (R 0 1).2 = (R (Equiv.swap 0 1 0) (Equiv.swap 0 1 1)).2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact hR.1 1 0
    · refine Eventually.of_forall fun R => ?_
      change (R 1 2).2 = (R (Equiv.swap 0 1 0) (Equiv.swap 0 1 2)).2
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
  exact ⟨φ, hφ, μ, d.q, t, d.path, d.mono, d.right, d.pos, d.cap, fun i j hij => (sy.edges hij).quasiMeasurePreserving.ae ed, ck, p1, p2, sy.scalar.scalar none⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.exists_track
