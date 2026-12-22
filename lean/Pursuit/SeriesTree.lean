import Pursuit.SeriesLimit
/-! **The law of the tree overlap, and averages over the array.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

namespace Drawer
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {K : Ω → Measure S} (d : Drawer P K)

omit [IsProbabilityMeasure P] in
/-- The law of the draws at fixed randomness. -/
theorem pick_law (n : ℕ) : ∀ᵐ ω ∂P, MeasurePreserving (fun z : Seeds => d.pick n (ω, z)) iid (Measure.pi fun _ : Fin n => K ω) := d.law.mono fun ω h => by
  have fm : Measurable fun x : unitInterval => d.F (ω, x) := d.meas.comp measurable_prodMk_left
  have q := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure unitInterval)) (f := fun _ x => d.F (ω, x)) fun _ => fm.aemeasurable
  refine ⟨(d.pick_meas n).comp measurable_prodMk_left, ?_⟩
  have fp : Measurable fun (x : Fin n → unitInterval) (i : Fin n) => d.F (ω, x i) := measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i)
  have r := Measure.map_map (μ := iid) fp (take_law n).measurable
  rw [(take_law n).map_eq] at r
  refine r.symm.trans (q.trans ?_)
  simp only [h]

omit [IsProbabilityMeasure P] in
/-- The law of two draws. -/
theorem two {E : Set (S × S)} (hE : MeasurableSet E) : (P.prod iid) {w | (d.F (w.1, w.2 0), d.F (w.1, w.2 1)) ∈ E} = ∫⁻ ω, ((K ω).prod (K ω)) E ∂P := by
  have m : Measurable fun w : Ω × Seeds => (d.F (w.1, w.2 0), d.F (w.1, w.2 1)) :=
    (d.meas.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk (d.meas.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))
  refine (Measure.prod_apply (m hE)).trans ?_
  refine lintegral_congr_ae ?_
  filter_upwards [d.pick_law 2, d.prob] with ω h p
  have t := (measurePreserving_finTwoArrow (K ω)).comp h
  exact t.measure_preimage hE.nullMeasurableSet
end Drawer

variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ}
  [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

section stir
variable {ι : Type} [Fintype ι] {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] [StandardBorelSpace U] {J : Type} [Fintype J] {N : ℕ}
  (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {F : U → Matrix (Fin N) r ℝ}

/-- Averages of functions of a finite block of the array. -/
theorem Stir.arr_integral (hF : ∀ a i, Measurable fun u => F u a i) (x : J → ℝ) {n : ℕ} (f : (Fin n × Fin n → Block r) →ᵇ ℝ) :
    ∫ R, f (pan n R) ∂S.arr c ρ ν F x = draws ((site M ι ν).prod c.μ) (S.gibbs c ρ x) n fun _ z => f (tableau (cell c F) n z) := by
  set d := Classical.choice (S.drawer c ρ ν x) with hd
  have mc := cell_meas c hF
  have sm := d.sheet_meas mc
  have panm : Measurable (pan (X := Block r) n) := measurable_pi_lambda _ fun z => (measurable_pi_apply _).comp (measurable_pi_apply _)
  have fp : Measurable fun R : Sheet (Block r) => f (pan n R) := f.continuous.measurable.comp panm
  have pansheet (w) : pan n (d.sheet (cell c F) w) = tableau (cell c F) n (d.pick n w) := by
    funext z; simp only [pan, Drawer.sheet, tableau, Fin.val_inj]; rfl
  change ∫ R, f (pan n R) ∂(((site M ι ν).prod c.μ).prod iid).map (d.sheet (cell c F)) = _
  rw [integral_map sm.aemeasurable fp.aestronglyMeasurable]
  simp only [pansheet]
  exact d.pick_integral (Φ := fun _ s => f (tableau (cell c F) n s)) ((f.continuous.measurable.comp (tableau_meas mc n)).comp measurable_snd) (B := ‖f‖)
    (Eventually.of_forall fun w => f.norm_coe_le_norm _)

omit [DecidableEq r] in
/-- The law of the tree overlap. -/
theorem Stir.arr_tree [DecidableEq r] (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (hF : ∀ a i, Measurable fun u => F u a i) (x : J → ℝ) :
    (S.arr c ρ ν F x).map (fun R => (R 0 1).2) = Observation.uniform.map (round s) := by
  set d := Classical.choice (S.drawer c ρ ν x) with hd
  have mc := cell_meas c hF
  have sm := d.sheet_meas mc
  have m2 : Measurable fun R : Sheet (Block r) => (R 0 1).2 := measurable_snd.comp ((measurable_pi_apply 1).comp (measurable_pi_apply 0))
  ext E hE
  change ((((site M ι ν).prod c.μ).prod iid).map (d.sheet (cell c F))).map _ E = _
  rw [Measure.map_map m2 sm, Measure.map_apply (m2.comp sm) hE]
  have t := c.tilted_depth (ρ := ρ) (σ := site M ι ν) (mass1_light (ι := ι) (S.K0 x)) h0 h1 hm (S.load x) hE
  have mE : MeasurableSet {z : (c.J × U) × (c.J × U) | code s (c.dist z.1.1 z.2.1) ∈ E} := (measurable_snd.comp mc) hE
  rw [← t]
  refine Eq.trans (congrArg _ ?_) (d.two mE)
  ext w
  simp [Drawer.sheet, cell]
end stir

namespace Series
variable {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

theorem law_tree (N : ℕ) (w : Θ × (ℕ → ℝ)) : (S.law N w : Measure (Sheet (Block r))).map (fun R => (R 0 1).2) = Observation.uniform.map (round s) :=
  (S.sys N w.1).arr_tree (S.tr N) (S.ρ N) (S.ν N) S.h0 S.h1 S.hm (S.F_meas N) _

/-- **Limits keep the law of the tree overlap.** -/
theorem limit_tree {w : Θ × (ℕ → ℝ)} {φ : ℕ → ℕ} {μ : ProbabilityMeasure (Sheet (Block r))} (h : Tendsto (fun n => S.law (φ n) w) atTop (𝓝 μ)) :
    (edge (μ : Measure (Sheet (Block r)))).map Prod.snd = Observation.uniform.map (round s) := tree_law h fun _ => S.law_tree _ _
end Series
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.arr_integral
#print axioms Projection.Gibbs.Series.limit_tree
