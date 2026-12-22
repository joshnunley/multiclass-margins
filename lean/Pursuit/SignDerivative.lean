import Pursuit.SignScore
/-! The annealed identity only needs to hold near zero. Differentiation
is justified here, including the interchange with the integral. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock.Sign
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem linear {F u m : Ω → ℝ} {n : ℕ} {s a : ℝ}
    (mf : Measurable F) (mu : Measurable u) (mm : Measurable m)
    (bf : ∀ᵐ w ∂μ, |F w| ≤ 1) (bu : ∀ᵐ w ∂μ, |u w| ≤ n) (bm : ∀ᵐ w ∂μ, |m w| ≤ 1)
    (law : ∀ᶠ t in 𝓝 (0:ℝ), (∫ w, F w * ratio n (u w) (m w) t ∂μ) =
      a * Real.tanh (t*s)) :
    (∫ w, F w * (u w - n*m w) ∂μ) = a * s := by
  let f := fun t w => F w * ratio n (u w) (m w) t
  let g := fun t w => F w * change n (u w) (m w) t
  have hm (t) : Measurable (f t) := by unfold f ratio part; fun_prop
  obtain ⟨C,b⟩ := bound n
  have i : Integrable (f 0) μ := by
    refine Integrable.of_bound (hm _).aestronglyMeasurable 1 ?_
    simpa [f,Real.norm_eq_abs] using bf
  have d : AEStronglyMeasurable (g 0) μ := by
    simp only [g,change_zero]
    exact (mf.mul (mu.sub (measurable_const.mul mm))).aestronglyMeasurable
  have e := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    (Icc_mem_nhds (by norm_num : (-1:ℝ) < 0) (by norm_num : (0:ℝ) < 1))
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable) i d
    (bound:=fun _ => C) (by
      filter_upwards [bf,bu,bm] with w hf hu hw
      intro t ht
      unfold g
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hf)).trans
        (b _ _ _ hu hw (abs_le.mpr ht))) (integrable_const _) (by
      filter_upwards [bm] with w hw
      exact fun t _ => (ratio_deriv n (u w) hw t).const_mul _)
  simpa [g] using e.2.unique (((bias s).const_mul a).congr_of_eventuallyEq law)

theorem expand {F m : Ω → ℝ} {n : ℕ} {e : Fin n → Ω → ℝ} {s a : ℝ}
    (mf : Measurable F) (me : ∀ j, Measurable (e j)) (mm : Measurable m)
    (bf : ∀ᵐ w ∂μ, |F w| ≤ 1) (be : ∀ j, ∀ᵐ w ∂μ, |e j w| ≤ 1) (bm : ∀ᵐ w ∂μ, |m w| ≤ 1)
    (law : ∀ᶠ t in 𝓝 (0:ℝ), (∫ w, F w * ratio n (∑ j, e j w) (m w) t ∂μ) =
      a * Real.tanh (t*s)) :
    (∑ j, ∫ w, F w * e j w ∂μ) - n * (∫ w, F w * m w ∂μ) = a * s := by
  have u : ∀ᵐ w ∂μ, |∑ j, e j w| ≤ (n:ℝ) := by
    filter_upwards [ae_all_iff.mpr be] with w hw
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun j _ => hw j)).trans (by simp))
  have r {x : Ω → ℝ} (mx : Measurable x) (bx : ∀ᵐ w ∂μ, |x w| ≤ 1) :
      Integrable (fun w => F w * x w) μ := by
    refine Integrable.of_bound (mf.mul mx).aestronglyMeasurable 1 ?_
    filter_upwards [bf,bx] with w h k
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_one₀ h (abs_nonneg _) k
  have v := linear mf (Finset.measurable_sum _ (fun j _ => me j)) mm bf u bm law
  simp_rw [mul_sub,Finset.mul_sum,mul_left_comm (F _) (n:ℝ)] at v
  rw [integral_sub (integrable_finsetSum _ (fun j _ => r (me j) (be j)))
    ((r mm bm).const_mul _),integral_const_mul,integral_finsetSum _ (fun j _ => r (me j) (be j))] at v
  exact v

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.linear
#print axioms Projection.Clock.Sign.expand
