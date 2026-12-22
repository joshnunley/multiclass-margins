import Pursuit.SignRule
import Pursuit.LeafMarginal
/-! For any old sampling law, the likelihood ratio in the finite trial
is the product density of the actual tilted draw. -/
open MeasureTheory Set Filter Real
open scoped unitInterval ENNReal
noncomputable section
namespace Projection.Clock.Sign
open Projection.Replica

theorem tilt_map {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (h : MeasurePreserving g μ ν)
    {L : X → ℝ} {K : Y → ℝ} (k : Measurable K) (e : ∀ x, L x = K (g x)) :
    MeasurePreserving g (tilt μ L) (tilt ν K) := by
  have z : (∫ x, L x ∂μ) = ∫ y, K y ∂ν := by
    rw [show L = K ∘ g from funext e]
    exact transport h k
  unfold tilt
  rw [z,show L = K ∘ g from funext e]
  exact Cascade.density_push (f:=fun y => ENNReal.ofReal (K y / (∫ y, K y ∂ν))) h
    (k.div_const _).ennreal_ofReal

variable {c x : ℝ} {a : Tree c} (l : Level a x) (t : ℝ) (b : a.B × Coins)
  {n : ℕ} (i : Fin n) {A : Set (Square n)}

def Level.W (v : I) := exp (t * l.color b v)

theorem Level.W_meas : Measurable (l.W t b) :=
  ((l.meas.comp (measurable_prodMk_left (x:=b))).const_mul t).exp

theorem Level.W_bound (v : I) : l.W t b v ∈ Icc (exp (-|t|)) (exp |t|) := by
  have h : |t * l.color b v| ≤ |t| := by simp [color,abs_mul]
  exact ⟨exp_le_exp.mpr (abs_le.mp h).1,exp_le_exp.mpr (abs_le.mp h).2⟩

theorem Level.Z : (∫ v, l.W t b v) = part (l.center b) t := by
  have h : Integrable (l.color b) volume :=
    Integrable.of_bound (l.meas.comp measurable_prodMk_left).aestronglyMeasurable 1
      (Eventually.of_forall fun v => by simp [color,Real.norm_eq_abs])
  have e (v) : l.W t b v = (exp t + exp (-t))/2 + l.color b v * ((exp t - exp (-t))/2) := by
    unfold W color
    cases b.2 (l.address (a.pick (b.1,v))) <;> simp [spin] <;> ring
  simp_rw [e]
  rw [integral_add (integrable_const _) (h.mul_const _),integral_const,probReal_univ,
    one_smul,integral_mul_const,part,center]
  ring

theorem Level.product (z : Fin n → I) : l.reweight n t (b,z) =
    (∏ j, l.W t b (z j)) * ((∫ v, l.W t b v)^n)⁻¹ := by
  rw [l.Z t b]
  simp only [W,reweight,ratio,Finset.mul_sum,exp_sum,div_eq_mul_inv]

theorem Level.conditional (A : Set (Square n)) :
    (∫ z, l.obs i A (b,z) * l.reweight n t (b,z) ∂inputs n) =
      ∫ z, l.obs i A (b,z) ∂copies (tilt volume (l.W t b)) (Fin n) := by
  rw [tilted_test (exp_pos _) (l.W_meas t b) (l.W_bound t b),Fintype.card_fin,←integral_mul_const]
  simp_rw [l.product t b,mul_assoc]

theorem Level.integrable (hA : MeasurableSet A) :
    Integrable (fun z => l.obs i A z * l.reweight n t z) ((base a.μ 0).prod (inputs n)) := by
  refine Integrable.of_bound ((l.obs_meas i hA).mul (l.weight_meas t)).aestronglyMeasurable
    (exp |t| ^ n * (exp (-|t|) ^ n)⁻¹) (Eventually.of_forall ?_)
  rintro ⟨y,z⟩
  have h := normalizer_bounds (μ:=volume) (exp_pos _) (l.W_meas t y) (l.W_bound t y)
  have p := prod_bound (fun j => l.W t y (z j)) (u:=exp |t|) (fun j =>
    ⟨(exp_pos _).le,(l.W_bound t y (z j)).2⟩)
  rw [norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _)
    (show ‖l.obs i A (y,z)‖ ≤ 1 by simpa [Real.norm_eq_abs] using l.obs_bd i A (y,z))).trans
  rw [l.product t y,norm_mul,norm_inv,Real.norm_eq_abs ((∫ v, l.W t y v)^n),abs_of_pos
    (pow_pos ((exp_pos _).trans_le h.1) _)]
  exact mul_le_mul (by simpa using p) (inv_anti₀
    (pow_pos (exp_pos _) _) (pow_le_pow_left₀ (exp_pos _).le h.1 _))
    (inv_nonneg.mpr (pow_nonneg ((exp_pos _).le.trans h.1) _)) (by positivity)

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.tilt_map
#print axioms Projection.Clock.Sign.Level.Z
#print axioms Projection.Clock.Sign.Level.conditional
#print axioms Projection.Clock.Sign.Level.integrable
