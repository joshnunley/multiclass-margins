import Pursuit.Genealogy
/-! From the horizontal test identity in the limiting arrays to the price.
The finite-dimensional divergence and Gaussian differentiation are separate
inputs. The test sees the spin and ancestry score, never the hidden level. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : ℝ → Mat ι} {ρ z : ℝ → ℝ} {a₁ q₁ : Mat ι}

theorem observed_price (ha : Path a) (hq : Path q) (hra : Right a) (hrq : Right q)
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hb : ∀ s ∈ Ico (0:ℝ) 1, q s ≤ 1)
    (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    (hf : ∀ s ∈ Ico (0:ℝ) 1, ∀ t ∈ Ico (0:ℝ) 1, q s = q t → ρ s = ρ t → a s = a t)
    (ht : Tested (score q ρ) a q) :
    Price a q (B a q 0) ∧ (1-q₁).PosDef ∧
      1 + a₁ - tail (pair a q) 0 = (1-q₁)⁻¹ :=
  price_certificate ha.int hq.int (ha.times hq).int hra hrq ha₁ hq₁ hb
    (conditioned ha hq (score_ok hq hm hrq hρ) (flat_of_response hm hρ hf) ht)

/- Projector calculation before passing to the limit. U,V,W have
already been scaled by 1/sqrt(N). W may be any replica. -/
section Finite
variable {n : Type} [Fintype n] [DecidableEq n]
def horizontal (U V : Matrix n ι ℝ) := ((1:Matrix n n ℝ) - U * Uᵀ) * V

omit [DecidableEq ι] in
theorem projector (U V W : Matrix n ι ℝ) :
    Wᵀ * horizontal U V = Wᵀ * V - (Wᵀ * U) * (Uᵀ * V) := by
  rw [horizontal,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub]
  simp only [Matrix.mul_assoc]

theorem vanish (U V : Matrix n ι ℝ) (hu : Uᵀ * U = 1) :
    Uᵀ * horizontal U V = 0 := by
  rw [projector,hu,Matrix.one_mul,sub_self]

theorem interaction (U V W : Matrix n ι ℝ) (hv : Vᵀ * V = 1)
    (a₁₁ a₁₂ a₁₃ : Mat ι) :
    a₁₁ * (Uᵀ * horizontal U V) + a₁₂ * (Vᵀ * horizontal U V) -
      (2:ℝ) • (a₁₃ * (Wᵀ * horizontal U V)) =
    a₁₁ * (Uᵀ * V - (Uᵀ * U) * (Uᵀ * V)) +
      a₁₂ * (1 - (Vᵀ * U) * (Uᵀ * V)) -
      (2:ℝ) • (a₁₃ * (Wᵀ * V - (Wᵀ * U) * (Uᵀ * V))) := by
  rw [projector,projector,projector,hv]
end Finite

/-- Only the finite horizontal expectation, its two interaction limits
and a vanishing remainder are used. An input matrix of test integrals
may be supplied separately for each test function. -/
structure LimitData (z : ℝ → ℝ) (a q : ℝ → Mat ι) (g : ℝ →ᵇ ℝ) where
  lhs : ℕ → Mat ι
  second : ℕ → Mat ι
  denom : ℕ → Mat ι
  finite : Tendsto (fun n => lhs n - (second n - (2:ℝ) • denom n)) atTop (𝓝 0)
  first_limit : Tendsto lhs atTop (𝓝 (∫ s, g (z s) • q s ∂uniform))
  second_limit : Tendsto second atTop (𝓝 (∫ s, g (z s) • (a s * (1-(q s)^2)) ∂uniform))
  third_limit : Tendsto denom atTop
    (𝓝 (triple (fun s u v => g (z s) • third a q s u v)))

theorem from_limits (ha : Path a) (hq : Path q) (hz : Score z)
    (d : ∀ g, LimitData z a q g) : Tested z a q := by
  intro g
  have e := tendsto_nhds_unique ((d g).first_limit.sub
    ((d g).second_limit.sub ((d g).third_limit.const_smul (2:ℝ)))) (d g).finite
  have hh : Path (fun s => a s * (1-(q s)^2)) := by
    simp only [pow_two]
    exact ha.times ((Path.const 1).minus (hq.times hq))
  simp only [mainTerm,smul_sub]
  rw [integral_sub (hh.test_int hz g) (hq.test_int hz g),sub_eq_zero.mp e]
  abel

end Projection.Ordered
#print axioms Projection.Ordered.observed_price
#print axioms Projection.Ordered.projector
#print axioms Projection.Ordered.vanish
#print axioms Projection.Ordered.interaction
#print axioms Projection.Ordered.from_limits
