import Pursuit.PriceStrict
import Pursuit.TrialSupport
/-! Identification of the grid minimizer with the response to its
trial price. Only the two derivatives towards this selector are used. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered Direct
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a p q b u v : Curves ι} {A S Φ : Curves ι → ℝ} {α t : ℝ} {L M : Mat ι}

def SpinSlope (A : Curves ι → ℝ) (u v a : Curves ι) : Prop :=
  Tendsto (fun r => (A (segment u v r) - A u) / r) (𝓝[>] 0)
    (𝓝 (bil a (v-u)/2))

theorem identify (hu : Pair a u L) (hv : Pair b v M)
    (hmin : ∀ r ∈ Ioc (0:ℝ) 1,
      A u + α * Φ u ≤ A (segment u v r) + α * Φ (segment u v r))
    (ha : SpinSlope A u v a) (hp : ChannelSlope Φ u v p) (hb : b = α • p) :
    EqOn u v (Ico (0:ℝ) 1) := by
  have h : 0 ≤ bil a (v-u)/2 + α*(-(bil p (v-u))/2) := by
    apply ge_of_tendsto (ha.add (Tendsto.const_mul α hp))
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with r hr
    rw [←mul_div_assoc,←add_div]
    exact div_nonneg (by linarith [hmin r hr]) hr.1.le
  apply fun s hs => strict hu hv ?_ s hs
  rw [sub_left (q := u-v) hu.ha hv.ha (hu.hq.minus hv.hq),sub_right hu.ha hu.hq hv.hq,
    sub_right hv.ha hu.hq hv.hq]
  have e : bil b (v-u) = α * bil p (v-u) := by rw [hb,scale_left]
  rw [sub_right hv.ha hv.hq hu.hq] at e
  rw [sub_right hu.ha hv.hq hu.hq] at h
  linarith

theorem price_sign {ρ : ℝ → ℝ} {a₁ q₁ : Mat ι}
    (ha : Path a) (hq : Path q) (hra : Right a) (hrq : Right q)
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hmax : ∀ s ∈ Ico (0:ℝ) 1, q s ≤ 1)
    (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    (hf : ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, q s = q r → ρ s = ρ r → a s = a r)
    (hg : Tested (score q ρ) a q)
    (ho : MonotoneOn a (Ico 0 1)) (h0 : 0 ≤ q 0)
    (hv : Pair b v M) (hu : EqOn u v (Ico (0:ℝ) 1))
    (ht : 0 < t) (he : Interpolates t α a b p) :
    0 ≤ bil (α • p - b) (q-u) := by
  have hc := observed_price ha hq hra hrq ha₁ hq₁ hmax hm hρ hf hg
  have hd : Pair a q (B a q 0) := ⟨ha,hq,hra,hrq,ho,h0,hc.1⟩
  refine (Direct.sign hd hv ht he).trans_eq ?_
  apply integral_congr_ae
  filter_upwards [inside] with s hs
  rw [Pi.sub_apply q,Pi.sub_apply q,hu hs]
end Projection.Pressure
#print axioms Projection.Pressure.identify
#print axioms Projection.Pressure.price_sign
