import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Transfer from fixed replica moments to the common random denominator.
Both disorder spaces and numerator weights may vary with the index. -/
noncomputable section
namespace Projection.Replica
open Set Filter MeasureTheory Polynomial
open scoped Topology

structure Row (l u M : ℝ) where
  Ω : Type
  [space : MeasurableSpace Ω]
  μ : Measure Ω
  A : Ω → ℝ
  Z : Ω → ℝ
  integrable : Integrable A μ
  size : (∫ w, |A w| ∂μ) ≤ M
  meas : Measurable Z
  bounds : ∀ᵐ w ∂μ, Z w ∈ Icc l u

attribute [instance] Row.space
variable {l u M : ℝ} (r : Row l u M)
def Row.E (f : ℝ → ℝ) := ∫ w, r.A w * f (r.Z w) ∂r.μ

theorem Row.int {f : ℝ → ℝ} (hf : Measurable f) (hc : ContinuousOn f (Icc l u)) :
    Integrable (fun w => r.A w * f (r.Z w)) r.μ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact r.integrable.mul_bdd (hf.comp r.meas).aestronglyMeasurable
    (r.bounds.mono fun _ hw => hC _ hw)

theorem Row.err {f : ℝ → ℝ} (hf : Measurable f) (hc : ContinuousOn f (Icc l u))
    (p : ℝ[X]) {η : ℝ} (ht : 0 ≤ η) (hp : ∀ x ∈ Icc l u, |eval x p - f x| < η) :
    |r.E (fun x => eval x p) - r.E f| ≤ η * M := by
  rw [Row.E,Row.E,← integral_sub (r.int p.continuous.measurable p.continuous.continuousOn)
    (r.int hf hc),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have ha : Integrable (fun w => |r.A w|) r.μ := r.integrable.abs
  calc
    _ ≤ ∫ w, η * |r.A w| ∂r.μ := by
      refine integral_mono_ae ((r.int p.continuous.measurable p.continuous.continuousOn).sub
        (r.int hf hc)).norm (ha.const_mul _) ?_
      filter_upwards [r.bounds] with w hw
      simp only [Real.norm_eq_abs,← mul_sub,abs_mul]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hp _ hw).le (abs_nonneg _)
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left r.size ht

theorem Row.add (p q : ℝ[X]) :
    r.E (fun x => eval x (p+q)) =
      r.E (fun x => eval x p) + r.E (fun x => eval x q) := by
  simp only [E,eval_add,mul_add]
  exact integral_add (r.int p.continuous.measurable p.continuous.continuousOn)
    (r.int q.continuous.measurable q.continuous.continuousOn)

theorem Row.mono (n : ℕ) (a : ℝ) :
    r.E (fun x => eval x ((monomial n) a)) = a * r.E (fun x => x^n) := by
  simp only [E,eval_monomial,mul_left_comm (r.A _) a,integral_const_mul]

variable {a b : ℕ → Row l u M}
def Moments (a b : ℕ → Row l u M) : Prop :=
  ∀ k : ℕ, Tendsto (fun n => (a n).E (fun x => x^k) - (b n).E (fun x => x^k)) atTop (𝓝 0)

theorem Moments.poly (h : Moments a b) (p : ℝ[X]) :
    Tendsto (fun n => (a n).E (fun x => eval x p) - (b n).E (fun x => eval x p))
      atTop (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Row.add,add_sub_add_comm]
    simpa only [add_zero] using hp.add hq
  | monomial k c =>
    simp only [Row.mono,← mul_sub]
    simpa only [mul_zero] using (h k).const_mul c

theorem Moments.transfer (h : Moments a b) (hm : 0 < M)
    {f : ℝ → ℝ} (hf : Measurable f) (hc : ContinuousOn f (Icc l u)) :
    Tendsto (fun n => (a n).E f - (b n).E f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let η := ε / 4 / M
  have ht : 0 < η := div_pos (by linarith) hm
  have em : η * M = ε / 4 := div_mul_cancel₀ _ hm.ne'
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn l u f hc η ht
  filter_upwards [Metric.tendsto_nhds.mp (h.poly p) (ε/2) (by linarith)] with n hn
  have ha := (a n).err hf hc p ht.le hp
  have hb := (b n).err hf hc p ht.le hp
  rw [Real.dist_eq,sub_zero] at hn ⊢
  rw [em] at ha hb
  rcases abs_le.mp ha with ⟨_,_⟩
  rcases abs_le.mp hb with ⟨_,_⟩
  rcases abs_lt.mp hn with ⟨_,_⟩
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Moments.log (h : Moments a b) (hm : 0 < M) (hl : 0 < l) :
    Tendsto (fun n => (a n).E Real.log - (b n).E Real.log) atTop (𝓝 0) :=
  h.transfer hm Real.measurable_log (continuousOn_id.log (fun _ hx => (hl.trans_le hx.1).ne'))

theorem Moments.restore (h : Moments a b) (hm : 0 < M) (hl : 0 < l) (m : ℕ) :
    Tendsto (fun n => (a n).E (fun x => (x^m)⁻¹) - (b n).E (fun x => (x^m)⁻¹))
      atTop (𝓝 0) :=
  h.transfer hm ((measurable_id.pow_const m).inv)
    ((continuousOn_id.pow m).inv₀ (fun _ hx => pow_ne_zero _ (hl.trans_le hx.1).ne'))

end Projection.Replica
#print axioms Projection.Replica.Row.err
#print axioms Projection.Replica.Moments.poly
#print axioms Projection.Replica.Moments.log
#print axioms Projection.Replica.Moments.restore
