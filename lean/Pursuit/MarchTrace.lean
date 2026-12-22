import Pursuit.Settled
/-! **The terms of the tangent identity converge.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

theorem trace_mul_sum {r : Type} [Fintype r] (A B : Mat r) : (A * B).trace = ∑ p : r × r, A p.1 p.2 * B p.2 p.1 := by
  rw [Fintype.sum_prod_type]; rfl

namespace March
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y]
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable {T : March r X Y} {μ : ProbabilityMeasure (Sheet (Block r))} {q : ℝ → Mat r}

/-- **Averages of traces converge.** -/
theorem avg_trace (tr : Track T.law μ q) {m : ℕ} {F : (Fin m × Fin m → Mat r) → Mat r} (cF : Continuous F) (g : ℝ →ᵇ ℝ) {i₀ j₀ i j : Fin m} (h₀ : i₀ ≠ j₀) (hij : i ≠ j) {U : ℕ → ℕ → Mat r} {V : ℝ → Mat r}
    (mV : StronglyMeasurable V) {K : ℝ} (hU : ∀ n, ∀ d ≤ T.k n, ‖U n d‖ ≤ K) (hV : ∀ x, ‖V x‖ ≤ K) (c : ∀ᵐ x ∂uniform, Tendsto (fun n => U n (passed (T.s n) x)) atTop (𝓝 (V x))) :
    Tendsto (fun n => (T.S n).av (T.E n) m fun _ z => g (code (T.s n) (T.gen n z i₀ j₀)) * (U n (T.gen n z i j) * F (T.lap n z)).trace) atTop
      (𝓝 (∫ R, g (age i₀ j₀ R) * (V (age i j R) * F fun p => clip (R p.1 p.2).1).trace ∂(μ : Measure (Sheet (Block r))))) := by
  have ce (a b : r) : Continuous fun A : Mat r => A a b := continuous_id.matrix_elem a b
  have cf (p : r × r) : Continuous fun y => F y p.2 p.1 := (ce _ _).comp cF
  have mv (p : r × r) : Measurable fun x => V x p.1 p.2 := ((ce p.1 p.2).comp_stronglyMeasurable mV).measurable
  have hu (p : r × r) (n d) (hd : d ≤ T.k n) : |U n d p.1 p.2| ≤ K := (entry_le _ _ _).trans (hU n d hd)
  have hv (p : r × r) (x) : |V x p.1 p.2| ≤ K := (entry_le _ _ _).trans (hV x)
  have t := tendsto_finsetSum Finset.univ fun (p : r × r) _ => (T.avg tr (cf p) g h₀ hij (u := fun n d => U n d p.1 p.2) (mv p) (hu p) (hv p) (c.mono fun x hx => ((ce p.1 p.2).tendsto _).comp hx)).const_mul 1
  have ig (p : r × r) : Integrable (fun R : Sheet (Block r) => g (age i₀ j₀ R) * (F fun p => clip (R p.1 p.2).1) p.2 p.1 * V (age i j R) p.1 p.2) (μ : Measure (Sheet (Block r))) := by
    obtain ⟨G, hG⟩ := exists_soft (r := r) (cf p)
    have cp : Continuous (pan (X := Block r) m) := continuous_pi fun p => (continuous_apply _).comp (continuous_apply _)
    have m : Measurable fun R : Sheet (Block r) => g (age i₀ j₀ R) * G (pan m R) * V (age i j R) p.1 p.2 :=
      ((g.continuous.measurable.comp (age_meas _ _)).mul (G.continuous.comp cp).measurable).mul ((mv p).comp (age_meas _ _))
    refine (Integrable.of_bound m.aestronglyMeasurable (‖g‖ * ‖G‖ * K) (Eventually.of_forall fun R => ?_)).congr (Eventually.of_forall fun R => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul (g.norm_coe_le_norm _) (G.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)) (hv _ _) (abs_nonneg _) (by positivity)
    · change g _ * G (pan _ R) * _ = _
      rw [hG]; rfl
  have lim : ∑ p : r × r, 1 * ∫ R, g (age i₀ j₀ R) * (F fun p => clip (R p.1 p.2).1) p.2 p.1 * V (age i j R) p.1 p.2 ∂(μ : Measure (Sheet (Block r))) =
      ∫ R, g (age i₀ j₀ R) * (V (age i j R) * F fun p => clip (R p.1 p.2).1).trace ∂(μ : Measure (Sheet (Block r))) := by
    simp only [one_mul]
    rw [← integral_finsetSum _ fun p _ => ig p]
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    simp only [trace_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [lim] at t
  refine t.congr fun n => ?_
  rw [← (T.S n).av_sum (T.E n) m Finset.univ (fun _ => 1) fun p : r × r => T.term_ok n (cf p) g h₀ hij (hu p n)]
  congr 1
  funext _ z
  simp only [trace_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring
end March

/-- The covariance of a small rotation is a bounded measurable function. -/
theorem Scene.body_ok {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
    (S : Scene r s M N X Y J) [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [MeasurableSpace r] [MeasurableSingletonClass r]
    (h1 : ∀ i, s i < 1) (E : Finset (Fin M)) (e : Mat r) (b : Fin 3) {g : ℕ → ℝ} {C₁ : ℝ} (hg : ∀ d, |g d| ≤ C₁) :
    Measurable (Function.uncurry fun (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : Fin 3 → S.c.J × St N r) => g (S.c.dist (z 0).1 (z 1).1) * S.body E e ω (z 0) (z 1) (z b)) ∧
      ∃ K, ∀ ω (z : Fin 3 → S.c.J × St N r), |g (S.c.dist (z 0).1 (z 1).1) * S.body E e ω (z 0) (z 1) (z b)| ≤ K := by
  have C0 : 0 ≤ C₁ := (abs_nonneg _).trans (hg 0)
  have e0 := norm_nonneg e
  have mV (α β : r) := S.veer_meas e b α β
  have bV (z : Fin 3 → S.c.J × St N r) (α β : r) : |veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2) α β| ≤ 2 * ‖e‖ := (entry_le _ α β).trans (veer_norm e _ _ _)
  have mg := S.dist_meas g 1
  have mt : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => (trail S.P.A (S.c.dist (p.2 0).1 (p.2 b).1) * veer e (fr (p.2 0).2) (fr (p.2 1).2) (fr (p.2 b).2)).trace := by
    simp only [trace_mul_sum]
    exact Finset.measurable_fun_sum _ fun p _ => (S.dist_meas (fun d => trail S.P.A d p.1 p.2) b).mul (mV p.2 p.1)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ d ≤ k, ‖trail S.P.A d‖ ≤ T := by
    refine ⟨∑ d ∈ Finset.range (k + 1), ‖trail S.P.A d‖, fun d hd => ?_⟩
    exact Finset.single_le_sum (f := fun d => ‖trail S.P.A d‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have T0 : 0 ≤ T := (norm_nonneg _).trans (hT 0 (Nat.zero_le _))
  constructor
  · refine mg.mul (Measurable.add (Measurable.const_mul ?_ _) (Measurable.add ((mt.const_mul _).const_mul _) (S.ripple_meas e b)))
    exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (mV α β).mul ((S.slope_meas E i α 0).mul (S.slope_meas E i β b))
  · refine ⟨C₁ * (1 * (∑ _i ∈ E, ∑ _α : r, ∑ _β : r, 2 * ‖e‖ * (S.h.L * S.h.L)) + (1 * (N * (Fintype.card r * (T * (2 * ‖e‖)))) + S.wave * (2 * ‖e‖))), fun ω z => ?_⟩
    rw [abs_mul]
    refine mul_le_mul (hg _) ((abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))) (abs_nonneg _) C0
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine mul_le_mul (Real.sin_sq_le_one _) ?_ (abs_nonneg _) zero_le_one
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)))
      rw [abs_mul, abs_mul]
      exact mul_le_mul (bV z α β) (mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) S.h.L0) (by positivity) (by positivity)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul, Nat.abs_cast]
      refine mul_le_mul (Real.cos_sq_le_one _) (mul_le_mul_of_nonneg_left ((trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)) (by positivity) zero_le_one
      exact mul_le_mul (hT _ (Stir.top_le S.c _ _)) (veer_norm e _ _ _) (norm_nonneg _) T0
    · exact (S.ripple_le h1 _ (overlap_norm (fr_unit _) (fr_unit _)) _).trans (mul_le_mul_of_nonneg_left (veer_norm e _ _ _) S.wave_nonneg)
end Projection.Gibbs
#print axioms Projection.Gibbs.March.avg_trace
#print axioms Projection.Gibbs.Scene.body_ok
