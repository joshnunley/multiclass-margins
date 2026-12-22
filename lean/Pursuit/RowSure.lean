import Pursuit.LipLimit
import Pursuit.RowSteady
import Pursuit.TrimFrames
/-! **Concentration of the log normalizer.** One row with its mark changes the log normalizer by at
most twice the bound of the potential. So it is close to its mean with an error probability that is
exponentially small in the dimension, and the convergence is almost sure. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs

/-- **Bounded differences.** -/
theorem Steady.tails {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {M : ℕ} {c : ℝ} {f : (Fin M → Z) → ℝ} (h : Steady c f) (m : Measurable f) {δ : ℝ} (hδ : 0 ≤ δ) {v : ℝ≥0} (hv : M * c ^ 2 ≤ v) :
    (Measure.pi fun _ : Fin M => μ) {x | δ ≤ |f x - ∫ x', f x' ∂(Measure.pi fun _ : Fin M => μ)|} ≤ ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * v))) := by
  set P : Measure (Fin M → Z) := Measure.pi fun _ : Fin M => μ
  set e := ∫ x', f x' ∂P
  obtain ⟨x₀⟩ : Nonempty (Fin M → Z) := P.nonempty_of_neZero
  have sub : HasSubgaussianMGF (fun x => f x - e) v P := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · refine Integrable.of_bound ((m.sub_const e).const_mul t).exp.aestronglyMeasurable (Real.exp (|t| * (M * c + |f x₀ - e|))) (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have a := h.bdd x x₀
      have b : f x - e = (f x - f x₀) + (f x₀ - e) := by ring
      rw [b]
      exact (abs_add_le _ _).trans (add_le_add a le_rfl)
    · refine (h.moment m t).trans (Real.exp_le_exp.mpr ?_)
      have a := mul_le_mul_of_nonneg_right hv (show 0 ≤ t ^ 2 / 2 by positivity)
      have b : (M:ℝ) * (c ^ 2 * t ^ 2 / 2) = M * c ^ 2 * (t ^ 2 / 2) := by ring
      rw [b, mul_div_assoc]; exact a
  have a := sub.measure_ge_le hδ
  have b := sub.neg.measure_ge_le hδ
  have s : {x | δ ≤ |f x - e|} ⊆ {x | δ ≤ f x - e} ∪ {x | δ ≤ (-fun x => f x - e) x} := fun x hx => by
    rcases le_abs'.mp (show δ ≤ |f x - e| from hx) with q | q
    · exact Or.inr (show δ ≤ -(f x - e) by linarith)
    · exact Or.inl q
  have t : P.real {x | δ ≤ |f x - e|} ≤ 2 * Real.exp (-δ ^ 2 / (2 * v)) :=
    (measureReal_mono s).trans ((measureReal_union_le _ _).trans (by rw [two_mul]; exact add_le_add a b))
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal t

variable {r n d : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ}

/-- **The log normalizer** for given marks and rows. The frame has the law `σ`. -/
def logpart [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] (σ : Measure (Matrix (Fin d) (Fin r) ℝ)) (F : Y → (Fin r → ℝ) → ℝ) (y : Fin n → Y) (X : Fin n → Fin d → ℝ) : ℝ :=
  Real.log (∫ U, Real.exp (∑ i, F (y i) (Uᵀ *ᵥ X i)) ∂σ)

section one
variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] {ρ : Measure (St d (Fin r))} [IsProbabilityMeasure ρ]

theorem logpart_eq (y : Fin n → Y) (X : Fin n → Fin d → ℝ) : logpart (ρ.map fr) F y X = Real.log (∫ u, Real.exp (rowheat F Finset.univ y (fun q : Fin n × Fin d => X q.1 q.2) u) ∂ρ) := by
  rw [logpart, fr_embed.integral_map]
  rfl

theorem logpart_meas (mF : Measurable (Function.uncurry F)) : Measurable fun z : (Fin n → Y) × (Fin n → Fin d → ℝ) => logpart (ρ.map fr) F z.1 z.2 := by
  have mu : Measurable fun z : (Fin n → Y) × (Fin n → Fin d → ℝ) => (z.1, fun q : Fin n × Fin d => z.2 q.1 q.2) :=
    measurable_fst.prodMk (measurable_pi_lambda _ fun q => (measurable_pi_apply q.2).comp ((measurable_pi_apply q.1).comp measurable_snd))
  have a : Measurable fun z : (Fin n → Y) × (Fin n × Fin d → ℝ) => Real.log (∫ u, Real.exp (rowheat F Finset.univ z.1 z.2 u) ∂ρ) :=
    ((rowheat_meas mF Finset.univ).exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable.log
  simp only [logpart_eq]
  exact a.comp mu

/-- The mean of the log normalizer. -/
theorem logpart_mean (mF : Measurable (Function.uncurry F)) :
    ∫ z, logpart (ρ.map fr) F z.1 z.2 ∂(Measure.pi fun _ : Fin n => ν).prod (Law.gaussMatrix n d) = meanlog F ν ρ (Finset.univ : Finset (Fin n)) := by
  have q := (MeasurePreserving.id (Measure.pi fun _ : Fin n => ν)).prod (rows_law (r := Fin d) (Fin n))
  have mL := logpart_meas (ρ := ρ) (n := n) mF
  have j := integral_map (μ := (Measure.pi fun _ : Fin n => ν).prod (gauss (Fin n × Fin d))) q.measurable.aemeasurable (by rw [q.map_eq]; exact mL.aestronglyMeasurable)
  rw [q.map_eq] at j
  refine j.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
  exact logpart_eq z.1 fun a b => z.2 (a, b)

/-- The rows with their marks. -/
def pairs (w : Fin n → Y × (Fin d → ℝ)) : (Fin n → Y) × (Fin n → Fin d → ℝ) := (fun i => (w i).1, fun i => (w i).2)

theorem pairs_law : MeasurePreserving (pairs (Y := Y) (n := n) (d := d)) (Measure.pi fun _ : Fin n => ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) ((Measure.pi fun _ : Fin n => ν).prod (Law.gaussMatrix n d)) :=
  measurePreserving_arrowProdEquivProdArrow Y (Fin d → ℝ) (Fin n) (fun _ => ν) fun _ => Measure.pi fun _ : Fin d => gaussianReal 0 1

/-- One row changes the log normalizer by a bounded amount. -/
theorem logpart_steady (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) :
    Steady (2 * B) fun w : Fin n → Y × (Fin d → ℝ) => logpart (ρ.map fr) F (pairs w).1 (pairs w).2 := by
  intro w i p
  change |logpart (ρ.map fr) F (pairs (Function.update w i p)).1 (pairs (Function.update w i p)).2 - logpart (ρ.map fr) F (pairs w).1 (pairs w).2| ≤ 2 * B
  rw [logpart_eq, logpart_eq]
  refine log_close (rowheat_sec mF Finset.univ ((pairs (Function.update w i p)).1, fun q => (pairs (Function.update w i p)).2 q.1 q.2)) (rowheat_sec mF Finset.univ ((pairs w).1, fun q => (pairs w).2 q.1 q.2))
    (rowheat_le hB _ _ _) (rowheat_le hB _ _ _) fun u => ?_
  rw [rowheat, rowheat, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact add_le_add (hB _ _) (hB _ _)
  · intro j _ hj
    simp only [pairs, Function.update_of_ne hj, sub_self]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Concentration.** -/
theorem logpart_tails (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) {δ : ℝ} (hδ : 0 ≤ δ) {v : ℝ≥0} (hv : n * (2 * B) ^ 2 ≤ v) :
    ((Measure.pi fun _ : Fin n => ν).prod (Law.gaussMatrix n d)) {z | δ ≤ |logpart (ρ.map fr) F z.1 z.2 - meanlog F ν ρ (Finset.univ : Finset (Fin n))|} ≤
      ENNReal.ofReal (2 * Real.exp (-δ ^ 2 / (2 * v))) := by
  have q := pairs_law (ν := ν) (n := n) (d := d)
  have mL := logpart_meas (ρ := ρ) (n := n) mF
  have a := (logpart_steady (ρ := ρ) (n := n) mF hB).tails (μ := ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) (mL.comp q.measurable) hδ hv
  have e : ∫ w, logpart (ρ.map fr) F (pairs w).1 (pairs w).2 ∂(Measure.pi fun _ : Fin n => ν.prod (Measure.pi fun _ : Fin d => gaussianReal 0 1)) = meanlog F ν ρ (Finset.univ : Finset (Fin n)) := by
    rw [← logpart_mean mF, ← q.map_eq, integral_map q.measurable.aemeasurable mL.aestronglyMeasurable]
  rw [e] at a
  rw [← q.map_eq, Measure.map_apply q.measurable (measurableSet_le measurable_const (mL.sub_const _).abs)]
  exact a
end one
end Projection.Gibbs
#print axioms Projection.Gibbs.logpart_tails
