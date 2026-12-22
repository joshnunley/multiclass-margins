import Pursuit.PressurePair
/-! Support at a finite-cost grid minimizer by one-sided secants. The
comparison needs one grid competitor, the response to the trial price. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a p q b u v : Curves ι} {A S Φ : Curves ι → ℝ} {α t : ℝ}

def segment (u v : Curves ι) (r : ℝ) := (1-r) • u + r • v

def ChannelSlope (Φ : Curves ι → ℝ) (u v p : Curves ι) : Prop :=
  Tendsto (fun r => (Φ (segment u v r) - Φ u) / r) (𝓝[>] 0)
    (𝓝 (-(bil p (v-u))/2))

/-- Convexity of A, directional derivative of Φ, minimum along the
feasible segment and a supporting grid competitor give the trial support.
No differentiability of A or uniqueness of the minimizer is needed here. -/
theorem trial (hu : Path u) (hv : Path v) (hp : Path p)
    (hmin : ∀ r ∈ Ioc (0:ℝ) 1,
      A u + α * Φ u ≤ A (segment u v r) + α * Φ (segment u v r))
    (hconv : ∀ r ∈ Ioc (0:ℝ) 1, A (segment u v r) ≤ (1-r)*A u + r*A v)
    (hd : ChannelSlope Φ u v p) (hb : b = α • p)
    (hs : Supports A S b v) (hl : Dual A S b u) :
    Supports A S b u := by
  have e : A u - A v ≤ α * (-(bil p (v-u))/2) := by
    apply ge_of_tendsto (Tendsto.const_mul α hd)
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with r hr
    rw [← mul_div_assoc,le_div_iff₀ hr.1]
    linarith [hmin r hr,hconv r hr]
  rw [sub_right hp hv hu] at e
  subst b
  unfold Supports at hs ⊢
  unfold Dual at hl
  rw [scale_left] at hs hl ⊢
  linarith

/-- Explicit boundary between the inverse identities and the variational
lemma on the spin side. This is a premise, restricted to the given pair. -/
def SpinConverse (A S : Curves ι → ℝ) (a q : Curves ι) : Prop :=
  ∀ ℓ, Price a q ℓ → Supports A S a q

theorem comparison {ρ : ℝ → ℝ} {a₁ q₁ : Mat ι}
    (ha : Path a) (hq : Path q) (hra : Right a) (hrq : Right q)
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hmax : ∀ s ∈ Ico (0:ℝ) 1, q s ≤ 1)
    (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    (hf : ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, q s = q r → ρ s = ρ r → a s = a r)
    (hg : Tested (score q ρ) a q)
    (hs : SpinConverse A S a q) (hu : Path u) (hb : Path b) (h0 : Supports A S b u)
    (hd₁ : Dual A S b q) (hd₂ : Dual A S a u)
    (ht : 0 < t) (he : Interpolates t α a b p) :
    0 ≤ bil (α • p - b) (q-u) := by
  have hc := observed_price ha hq hra hrq ha₁ hq₁ hmax hm hρ hf hg
  exact derivative_sign ha hb hq hu (hs _ hc.1) h0 hd₁ hd₂ ht he
end Projection.Pressure
#print axioms Projection.Pressure.trial
#print axioms Projection.Pressure.comparison
