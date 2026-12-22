import Pursuit.SignTree
import Pursuit.SignDerivative
/-! A finite experiment. First sample n leaves and reweight each by
exp(t sign). In the second trial only the sign law is biased.
The equality of these expectations is a marked-tree input here. -/
open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Projection.Clock.Sign
variable {c x s : ℝ} {a : Tree c} (l : Level a x) {n : ℕ} (i : Fin n)
  {A : Set (Square n)}

def Level.reweight (n : ℕ) (t : ℝ) (z : Trials a n) :=
  ratio n (∑ j, l.color z.1 (z.2 j)) (l.center z.1) t

theorem Level.weight_meas (t : ℝ) : Measurable (l.reweight n t) := by
  have e : Measurable (fun z : Trials a n => ∑ j, l.color z.1 (z.2 j)) :=
    Finset.measurable_sum _ fun j _ => l.meas.comp
      (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have m := l.center_meas
  unfold reweight ratio part
  fun_prop

def Level.exchange (s : ℝ) : Prop :=
  ∀ n (i : Fin n) (A : Set (Square n)), MeasurableSet A → ∀ᶠ t in 𝓝 (0:ℝ),
    (∫ z, l.obs i A z * l.reweight n t z ∂(base a.μ 0).prod (inputs n)) =
    ∫ z, l.obs i A z ∂(base a.μ (t*s)).prod (inputs n)

def env (z : (a.B × Seeds) × Coins) := (z.1.1,z.2)

theorem Level.redraw (hA : MeasurableSet A) :
    (∫ z, l.nodes.test i (panels a.array n ⁻¹' A) z * l.center (env (a:=a) z)
      ∂(samples a.μ).prod (signs 0)) =
    ∫ z, l.nodes.test i (panels a.array n ⁻¹' A) z * l.nodes.val n z
      ∂(samples a.μ).prod (signs 0) := by
  let f := fun z : Trials a n × I => l.obs i A z.1 * l.color z.1.1 z.2
  have e : Measurable f := ((l.obs_meas i hA).comp measurable_fst).mul
    (l.meas.comp (measurable_fst.fst.prodMk measurable_snd))
  have k : Integrable f (((base a.μ 0).prod (inputs n)).prod volume) := by
    refine Integrable.of_bound e.aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    simpa [f,Real.norm_eq_abs,abs_mul,color] using l.obs_bd i A z.1
  have r := transport (sample a.μ n 0) ((l.obs_meas i hA).mul (l.center_meas.comp measurable_fst))
  refine r.trans (Eq.trans ?_ (transport (more a.μ n) e).symm)
  rw [integral_prod _ k]
  simp only [f,integral_const_mul,Pi.mul_apply,Function.comp_apply,center]

theorem Level.derivative (h : l.exchange s) (hA : MeasurableSet A) :
    (∑ j : Fin n, ∫ z, l.nodes.test i (panels a.array n ⁻¹' A) z * l.nodes.val j z
      ∂(samples a.μ).prod (signs 0)) - n * (∫ z,
        l.nodes.test i (panels a.array n ⁻¹' A) z * l.nodes.val n z
        ∂(samples a.μ).prod (signs 0)) = (samples a.μ).real (panels a.array n ⁻¹' A) * s := by
  have b := a.panels_meas n hA
  rw [← l.redraw i hA]
  refine expand (l.nodes.test_meas i b) (fun j => l.nodes.val_meas j)
    (l.center_meas.comp (measurable_fst.fst.prodMk measurable_snd))
    (Eventually.of_forall (l.nodes.test_bd i _)) (fun _ => Eventually.of_forall
      (fun _ => (l.nodes.val_abs _ _).le)) (Eventually.of_forall (fun _ => l.center_bd _)) ?_
  filter_upwards [h n i A hA] with t ht
  exact (transport (sample a.μ n 0) ((l.obs_meas i hA).mul (l.weight_meas t))).trans
    (ht.trans ((transport (sample a.μ n (t*s)) (l.obs_meas i hA)).symm.trans
      (l.nodes.post i b (t*s))))

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Level.redraw
#print axioms Projection.Clock.Sign.Level.derivative
