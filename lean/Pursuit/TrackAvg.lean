import Pursuit.Track
/-! **Averages along the sequence.** An average of a continuous function of the array times a function
of one tree overlap converges, also when that function changes with the system and is not
continuous. In particular the matrix overlap comes close to a function of the tree overlap. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

variable {r : Type} [Fintype r] [DecidableEq r] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- The tree overlaps of a sequence of arrays are close to uniform variables. -/
structure Aged (m : ℕ → ProbabilityMeasure (Sheet (Block r))) (b : ℕ → ℝ → ℝ) : Prop where
  near : Refine b
  law : ∀ n i j, i ≠ j → (m n : Measure (Sheet (Block r))).map (age i j) = uniform.map (b n)

variable {m : ℕ → ProbabilityMeasure (Sheet (Block r))} {μ : ProbabilityMeasure (Sheet (Block r))} {q : ℝ → Mat r} {b : ℕ → ℝ → ℝ}

omit [Fintype r] [DecidableEq r] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
theorem Aged.sub (h : Aged m b) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Aged (m ∘ φ) (fun n => b (φ n)) :=
  ⟨⟨fun _ => h.near.meas _, fun t ht => (h.near.shrink t ht).comp hφ.tendsto_atTop⟩, fun n => h.law (φ n)⟩

omit [Fintype r] [DecidableEq r] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
/-- A bounded factor in front of a function of a tree overlap. -/
theorem weigh {P : Measure (Sheet (Block r))} [IsProbabilityMeasure P] {i j : ℕ} {ν : Measure ℝ} (hP : P.map (age i j) = ν) {F : Sheet (Block r) → ℝ} (mF : Measurable F) {K : ℝ} (hK : ∀ R, |F R| ≤ K)
    {u v : ℝ → ℝ} (mu : Measurable u) (mv : Measurable v) {C : ℝ} (hu : ∀ x, |u x| ≤ C) (hv : ∀ x, |v x| ≤ C) :
    |∫ R, F R * u (age i j R) ∂P - ∫ R, F R * v (age i j R) ∂P| ≤ K * ∫ x, |u x - v x| ∂ν := by
  have ma := age_meas (r := r) i j
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK fun _ _ => (0, 0))
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hu 0)
  have ib {w : ℝ → ℝ} (mw : Measurable w) (hw : ∀ x, |w x| ≤ C) : Integrable (fun R => F R * w (age i j R)) P :=
    Integrable.of_bound (mF.mul (mw.comp ma)).aestronglyMeasurable (K * C) (Eventually.of_forall fun R => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hK R) (hw _) (abs_nonneg _) K0)
  have md : Measurable fun x => |u x - v x| := continuous_abs.measurable.comp (mu.sub mv)
  have id : Integrable (fun R => |u (age i j R) - v (age i j R)|) P :=
    Integrable.of_bound (md.comp ma).aestronglyMeasurable (C + C) (Eventually.of_forall fun R => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hu _) (hv _)))
  rw [← integral_sub (ib mu hu) (ib mv hv), ← hP, integral_map ma.aemeasurable md.aestronglyMeasurable, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono ((ib mu hu).sub (ib mv hv)).abs (id.const_mul K) fun R => ?_)
  change |F R * u (age i j R) - F R * v (age i j R)| ≤ K * |u (age i j R) - v (age i j R)|
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hK R) (abs_nonneg _)

omit [BorelSpace (Mat r)] in
/-- A function of the uniform variable is close to a continuous one. -/
theorem smooth_near {v : ℝ → ℝ} (mv : Measurable v) {C : ℝ} (hv : ∀ x, |v x| ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ →ᵇ ℝ, (∀ x, |g x| ≤ C) ∧ ∫ x, |v x - g x| ∂uniform ≤ ε := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hv 0)
  have iv : Integrable v uniform := Integrable.of_bound mv.aestronglyMeasurable C (Eventually.of_forall hv)
  obtain ⟨g, hg, ig⟩ := iv.exists_boundedContinuous_integral_sub_le hε
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => max (-C) (min C (g x))) (continuous_const.max (continuous_const.min g.continuous)) C fun x => ?_, fun x => ?_, ?_⟩
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · refine (integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) (iv.sub ig).norm (Eventually.of_forall fun x => ?_)).trans hg
    change |v x - max (-C) (min C (g x))| ≤ |v x - g x|
    have h := abs_le.mp (hv x)
    rcases le_total (g x) C with a | a
    · rcases le_total (-C) (g x) with a' | a'
      · rw [min_eq_right a, max_eq_right a']
      · rw [min_eq_right a, max_eq_left a', abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
    · rw [min_eq_left a, max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith

/-- **Convergence of averages.** -/
theorem Track.avg (T : Track m μ q) (h : Aged m b) (f : Sheet (Block r) →ᵇ ℝ) {i j : ℕ} (hij : i ≠ j) {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (mu : ∀ n, Measurable (u n)) (mv : Measurable v)
    {C : ℝ} (hu : ∀ n x, |u n x| ≤ C) (hv : ∀ x, |v x| ≤ C) (c : ∀ᵐ x ∂uniform, Tendsto (fun n => u n (b n x)) atTop (𝓝 (v x))) :
    Tendsto (fun n => ∫ R, f R * u n (age i j R) ∂(m n : Measure (Sheet (Block r)))) atTop (𝓝 (∫ R, f R * v (age i j R) ∂(μ : Measure (Sheet (Block r))))) := by
  have K0 := norm_nonneg f
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hv 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (‖f‖ + 1)) with hδ
  have δ0 : 0 < δ := by positivity
  have fδ : ‖f‖ * δ ≤ ε / 4 := by
    rw [hδ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  obtain ⟨g, hg, eg⟩ := smooth_near mv hv δ0
  have ca : Continuous fun R : Sheet (Block r) => age i j R := continuous_snd.comp ((continuous_apply j).comp (continuous_apply i))
  -- the continuous part
  have t1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp T.lim) (f * g.compContinuous ⟨_, ca⟩)
  -- the replacement
  have t2 : Tendsto (fun n => ∫ x, |u n (b n x) - g (b n x)| ∂uniform) atTop (𝓝 (∫ x, |v x - g x| ∂uniform)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C) (fun n => ?_) (integrable_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · exact (continuous_abs.measurable.comp (((mu n).comp (h.near.meas n)).sub (g.continuous.measurable.comp (h.near.meas n)))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hu _ _) (hg _))
    · filter_upwards [c, inside] with x hx hi
      exact (hx.sub ((g.continuous.tendsto _).comp (h.near.shrink x hi))).abs
  obtain ⟨N1, h1⟩ := (Metric.tendsto_atTop.mp t1) (ε / 4) (by positivity)
  obtain ⟨N2, h2⟩ := eventually_atTop.mp (t2.eventually (gt_mem_nhds (show ∫ x, |v x - g x| ∂uniform < 2 * δ by linarith)))
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have a1 := h1 n ((le_max_left _ _).trans hn)
  have a2 := h2 n ((le_max_right _ _).trans hn)
  have mg := g.continuous.measurable
  have w1 := weigh (P := (m n : Measure (Sheet (Block r)))) (h.law n i j hij) f.continuous.measurable (fun R => f.norm_coe_le_norm R) (mu n) mg (hu n) hg
  have w2 := weigh (P := (μ : Measure (Sheet (Block r)))) (T.clock i j hij).map_eq f.continuous.measurable (fun R => f.norm_coe_le_norm R) mv mg hv hg
  have md : Measurable fun x => |u n x - g x| := continuous_abs.measurable.comp ((mu n).sub mg)
  rw [integral_map (h.near.meas n).aemeasurable md.aestronglyMeasurable] at w1
  have b1 := w1.trans (mul_le_mul_of_nonneg_left a2.le K0)
  have b2 := w2.trans (mul_le_mul_of_nonneg_left eg K0)
  rw [Real.dist_eq] at a1 ⊢
  change |∫ R, f R * g (age i j R) ∂(m n : Measure (Sheet (Block r))) - ∫ R, f R * g (age i j R) ∂(μ : Measure (Sheet (Block r)))| < ε / 4 at a1
  rw [abs_lt] at a1
  rw [abs_le] at b1 b2
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, b1.1, b1.2, b2.1, b2.2]
end Projection.Gibbs
#print axioms Projection.Gibbs.Track.avg
