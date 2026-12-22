import Pursuit.Tilt
import Pursuit.Replica
/-! D is old disorder. Y contains the shared fresh disorder including the
marks. X is an old replica seed, and V an independent fresh terminal seed.
Any measurable realization of the old Gibbs kernel from D and X can be used.
Both tilted and auxiliary replicas are sampled conditionally on the SAME
pair (D,Y). -/
noncomputable section
namespace Projection.Replica
open MeasureTheory Filter Set
open scoped Topology

structure System (l u : ℝ) where
  D : Type
  Y : Type
  X : Type
  V : Type
  [msD : MeasurableSpace D]
  [msY : MeasurableSpace Y]
  [msX : MeasurableSpace X]
  [msV : MeasurableSpace V]
  old : Measure D
  shared : Measure Y
  seeds : Measure X
  final : Measure V
  [pD : IsProbabilityMeasure old]
  [pY : IsProbabilityMeasure shared]
  [pX : IsProbabilityMeasure seeds]
  [pV : IsProbabilityMeasure final]
  L : (D × Y) → X × V → ℝ
  meas : Measurable (Function.uncurry L)
  pos : 0 < l
  bd : ∀ w x, L w x ∈ Icc l u

attribute [instance] System.msD System.msY System.msX System.msV
  System.pD System.pY System.pX System.pV

variable {l u B : ℝ} {m : ℕ}
namespace System
variable (s : System l u)
abbrev noise := s.old.prod s.shared
abbrev base := s.seeds.prod s.final
abbrev Worlds := s.D × s.Y
abbrev Seed := s.X × s.V
def Z (w : s.Worlds) := ∫ x, s.L w x ∂s.base

theorem measL (w : s.Worlds) : Measurable (s.L w) :=
  s.meas.comp (measurable_const.prodMk measurable_id)

theorem measZ : Measurable s.Z :=
  s.meas.stronglyMeasurable.integral_prod_right.measurable

theorem rangeZ (w : s.Worlds) : s.Z w ∈ Icc l u :=
  normalizer_bounds s.pos (s.measL w) (s.bd w)

include s in
theorem top_pos : 0 < u := by
  obtain ⟨w,_⟩ := (Eventually.of_forall s.rangeZ : ∀ᵐ w ∂s.noise, s.Z w ∈ Icc l u).exists
  exact s.pos.trans_le ((s.rangeZ w).1.trans (s.rangeZ w).2)

def weights {I : Type} [Fintype I] (w : s.Worlds) (z : I → s.Seed) :=
  ∏ i, s.L w (z i)

theorem weights_bd {I : Type} [Fintype I] (w : s.Worlds) (z : I → s.Seed) :
    ‖s.weights w z‖ ≤ u ^ Fintype.card I :=
  prod_bound _ (fun i => ⟨s.pos.le.trans (s.bd w (z i)).1,(s.bd w (z i)).2⟩)

theorem weights_meas {I : Type} [Fintype I] :
    Measurable (Function.uncurry (s.weights (I:=I))) :=
  Finset.measurable_prod _ (fun i _ => s.meas.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem Zpow (w : s.Worlds) (k : ℕ) :
    (∫ z, s.weights w z ∂copies s.base (Fin k)) = s.Z w ^ k := by
  unfold weights
  rw [integral_fintype_prod_eq_prod (fun _ : Fin k => s.L w)]
  simp [Z]

abbrev Test (m : ℕ) := s.Worlds → (Fin m → s.Seed) → ℝ
def Numer (F : s.Test m) (w : s.Worlds) (z : Fin m → s.Seed) :=
  F w z * s.weights w z
def A (F : s.Test m) (w : s.Worlds) :=
  ∫ z, s.Numer F w z ∂copies s.base (Fin m)
def fresh (F : s.Test m) (k : ℕ) (w : s.Worlds) (z : Fin m ⊕ Fin k → s.Seed) :=
  F w (fun i => z (.inl i)) * s.weights w z

/-- One joint integral, with no resampling of the world w. -/
theorem expand (F : s.Test m) (w : s.Worlds) (k : ℕ) :
    s.A F w * s.Z w ^ k =
      ∫ z, s.fresh F k w z ∂copies s.base (Fin m ⊕ Fin k) := by
  rw [← s.Zpow w k, A,← integral_prod_mul (s.Numer F w) (s.weights w)]
  let h := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => s.base)
  rw [← h.integral_comp' (fun z => s.Numer F w z.1 * s.weights w z.2)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [fresh,weights,Fintype.prod_sum_type,← mul_assoc]
  rfl

theorem restored (F : s.Test m) (w : s.Worlds) :
    (∫ z, F w z ∂copies (tilt s.base (s.L w)) (Fin m)) =
      s.A F w * (s.Z w ^ m)⁻¹ := by
  rw [tilted_test s.pos (s.measL w) (s.bd w),Fintype.card_fin]
  rfl

structure Control (F : s.Test m) (B : ℝ) : Prop where
  int : Integrable (Function.uncurry F) (s.noise.prod (copies s.base (Fin m)))
  bound : (∫ z, ‖Function.uncurry F z‖ ∂s.noise.prod (copies s.base (Fin m))) ≤ B

variable {s} {F : s.Test m}

theorem Control.numer (h : s.Control F B) :
    Integrable (Function.uncurry (s.Numer F)) (s.noise.prod (copies s.base (Fin m))) :=
  h.int.mul_bdd s.weights_meas.aestronglyMeasurable
    (Eventually.of_forall fun z => s.weights_bd z.1 z.2)

theorem Control.size (h : s.Control F B) : (∫ w, |s.A F w| ∂s.noise) ≤ B * u^m := by
  calc
    _ ≤ ∫ w, ∫ z, ‖s.Numer F w z‖ ∂copies s.base (Fin m) ∂s.noise := by
      refine integral_mono h.numer.integral_prod_left.abs h.numer.integral_norm_prod_left ?_
      intro w
      change |s.A F w| ≤ _
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ (∫ z, ‖Function.uncurry F z‖ ∂s.noise.prod (copies s.base (Fin m))) * u^m := by
      erw [← integral_prod _ h.numer.norm,← integral_mul_const]
      apply integral_mono h.numer.norm (h.int.norm.mul_const _)
      intro z
      simp only [Function.uncurry,Numer,norm_mul]
      exact mul_le_mul_of_nonneg_left (by simpa using s.weights_bd z.1 z.2) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right h.bound (pow_nonneg s.top_pos.le _)

def row (s : System l u) {F : s.Test m} (h : s.Control F B) : Row l u (B * u^m) where
  Ω := s.Worlds
  μ := s.noise
  A := s.A F
  Z := s.Z
  integrable := h.numer.integral_prod_left
  size := h.size
  meas := s.measZ
  bounds := Eventually.of_forall s.rangeZ

theorem shared_expansion (h : s.Control F B) (k : ℕ) :
    (s.row h).E (fun x => x^k) =
     ∫ w, ∫ z, s.fresh F k w z ∂copies s.base (Fin m ⊕ Fin k) ∂s.noise :=
  integral_congr_ae (Eventually.of_forall fun w => s.expand F w k)

theorem shared_restoration (h : s.Control F B) :
    (s.row h).E (fun x => (x ^ m)⁻¹) =
      ∫ w, ∫ z, F w z ∂copies (tilt s.base (s.L w)) (Fin m) ∂s.noise :=
  integral_congr_ae (Eventually.of_forall fun w => (s.restored F w).symm)

def unitTest (s : System l u) : s.Test 0 := fun _ _ => 1

theorem unit_control (s : System l u) : s.Control s.unitTest 1 :=
  ⟨integrable_const _,by simp [Function.uncurry,unitTest]⟩

theorem shared_log (s : System l u) :
    (s.row s.unit_control).E Real.log = ∫ w, Real.log (s.Z w) ∂s.noise := by
  change (∫ w, s.A s.unitTest w * Real.log (s.Z w) ∂s.noise) = _
  simp [A,Numer,unitTest,weights]

end System
end Projection.Replica
#print axioms Projection.Replica.System.expand
#print axioms Projection.Replica.System.Control.size
#print axioms Projection.Replica.System.shared_expansion
#print axioms Projection.Replica.System.shared_restoration
#print axioms Projection.Replica.System.shared_log
