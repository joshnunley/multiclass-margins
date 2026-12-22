import Pursuit.PriceTrial
import Pursuit.PressureLimits
/-! Integrate the correction sign on arbitrary subsequences. The law μ
incorporates amplitudes and interpolation time. The endpoint controls
include the admissible vanishing perturbation. -/
open MeasureTheory Filter Set Matrix
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered

def Upper (x : ℕ → ℝ) (b : ℝ) : Prop := Lower (fun n => -x n) (-b)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A S Φ : Curves ι → ℝ} {b u v : Curves ι} {M : Mat ι} {α t : ℝ} {d : ℕ → ℝ}

/-- Analytic data on a single further array limit. In particular,
there is no assertion of nonnegative correction or price attainment
among the fields. -/
structure ArrayLimit (b u : Curves ι) (α t : ℝ) (d : ℕ → ℝ) where
  a : Curves ι
  p : Curves ι
  q : Curves ι
  ρ : ℝ → ℝ
  a₁ : Mat ι
  q₁ : Mat ι
  ha : Path a
  hq : Path q
  ra : Right a
  rq : Right q
  enda : Tendsto a (𝓝[<] 1) (𝓝 a₁)
  endq : Tendsto q (𝓝[<] 1) (𝓝 q₁)
  cap : ∀ s ∈ Ico (0:ℝ) 1, q s ≤ 1
  mono : MonotoneOn q (Ico 0 1)
  ancestry : Score ρ
  flat : ∀ s ∈ Ico (0:ℝ) 1, ∀ r ∈ Ico (0:ℝ) 1, q s = q r → ρ s = ρ r → a s = a r
  test : Tested (score q ρ) a q
  price_order : MonotoneOn a (Ico 0 1)
  base : 0 ≤ q 0
  interp : Interpolates t α a b p
  corr : Tendsto d atTop (𝓝 (bil (α • p - b) (q-u)))

theorem ArrayLimit.sign (h : ArrayLimit b u α t d) (hv : Direct.Pair b v M)
    (hu : EqOn u v (Ico (0:ℝ) 1)) (ht : 0 < t) : Lower d 0 :=
  lower_of_limit h.corr (price_sign h.ha h.hq h.ra h.rq h.enda h.endq h.cap h.mono
    h.ancestry h.flat h.test h.price_order h.base hv hu ht h.interp)

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : ℕ → Ω → ℝ} {c : ℝ} {lo hi : ℕ → ℝ}

theorem integrated_sign (hv : Direct.Pair b v M) (hu : EqOn u v (Ico (0:ℝ) 1))
    (time : Ω → ℝ) (ht : ∀ᵐ w ∂μ, 0 < time w)
    (hi : ∀ n, Integrable (F n) μ) (hc : ∀ n, ∀ᵐ w ∂μ, c ≤ F n w)
    (h : ∀ f : ℕ → ℕ, StrictMono f → ∃ g : ℕ → ℕ, StrictMono g ∧
      ∀ᵐ w ∂μ, ∀ i : ℕ → ℕ, StrictMono i → ∃ j : ℕ → ℕ, StrictMono j ∧
        Nonempty (ArrayLimit b u α (time w) (fun n => F (f (g (i (j n)))) w))) :
    Lower (fun n => ∫ w, F n w ∂μ) 0 := by
  apply refined_average hi hc
  intro f hf
  obtain ⟨g,hg,hw⟩ := h f hf
  refine ⟨g,hg,?_⟩
  filter_upwards [ht,hw] with w htw hs
  intro i hi'
  obtain ⟨j,hj,⟨e⟩⟩ := hs i hi'
  exact ⟨j,hj,e.sign hv hu htw⟩

omit [DecidableEq ι] in
theorem interpolation (h0 : Supports A S b u)
    (hl : Upper lo (α * Φ u + S b)) (hd : Lower d 0)
    (he : Tendsto (fun n => 2*(hi n - lo n) - (bil b u - d n)) atTop (𝓝 0)) :
    Upper hi (A u + α * Φ u) := by
  intro ε hε
  have hε' := half_pos hε
  filter_upwards [hl _ hε',hd _ hε',he.eventually (gt_mem_nhds hε')] with n hn hn' hn''
  unfold Supports at h0
  linarith
end Projection.Pressure
#print axioms Projection.Pressure.ArrayLimit.sign
#print axioms Projection.Pressure.integrated_sign
#print axioms Projection.Pressure.interpolation
