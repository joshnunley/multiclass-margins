import Pursuit.Feasible
import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! The possible laws at fixed marks, with the paths and the cost written as in
the paper. The one input is the marked pressure formula. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

/-- A step path of positive semidefinite matrices. The value is `q j` from the
time `s j` to the next one, and the last value is below the identity. -/
structure Path (r : ℕ) where
  l : ℕ
  s : Fin (l + 1) → ℝ
  q : Fin (l + 1) → Matrix (Fin r) (Fin r) ℝ
  start : s 0 = 0
  increasing : StrictMono s
  below : ∀ j, s j < 1
  psd : (q 0).PosSemidef
  mono : ∀ j : Fin l, (q j.succ - q j.castSucc).PosSemidef
  last : (1 - q (Fin.last l)).PosDef

namespace Path
variable {r : ℕ} (p : Path r)

/-- The increments, the first one from zero. -/
def inc (j : Fin (p.l + 1)) : Matrix (Fin r) (Fin r) ℝ := Fin.cases (p.q 0) (fun i => p.q i.succ - p.q i.castSucc) j

/-- The value at a time. -/
def at' (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := ∑ j, if p.s j ≤ t then p.inc j else 0

/-- `C_t = I - t q_t - ∫_t^1 q`. -/
def C (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := 1 - t • p.at' t - Matrix.of fun a b => ∫ v in t..1, p.at' v a b

/-- The cost of the frame. -/
def A : ℝ := ((((p.C 0)⁻¹ * p.q 0).trace + Real.log (p.C 0).det) +
  ∫ t in (0:ℝ)..1, (Real.log (p.C 0).det - Real.log (p.C t).det) / t ^ 2) / 2

/-- Independent Gaussian increments with their masses. The last one has mass one. -/
def steps : Steps r :=
  List.ofFn (fun j => (p.s j, multivariateGaussian 0 (p.inc j))) ++
    [(1, multivariateGaussian 0 (1 - p.q (Fin.last p.l)))]

theorem steps_good : Good p.steps := by
  intro s hs
  rw [steps, List.mem_append, List.mem_ofFn, List.mem_singleton] at hs
  rcases hs with ⟨j, rfl⟩ | rfl
  · exact ⟨p.start ▸ p.increasing.monotone (Fin.zero_le j), inferInstance⟩
  · exact ⟨zero_le_one, inferInstance⟩

theorem steps_le : ∀ s ∈ p.steps, s.1 ≤ 1 := by
  intro s hs
  rw [steps, List.mem_append, List.mem_ofFn, List.mem_singleton] at hs
  rcases hs with ⟨j, rfl⟩ | rfl
  · exact (p.below j).le
  · exact le_rfl
end Path

variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- `log Z / d` for the test `H`. -/
def logZ (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)) (H : Joint Θ r → ℝ) (θ : ∀ k, Fin (n k) → Θ)
    (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) (k : ℕ) : ℝ :=
  Real.log (∫ U, Real.exp (∑ i, H (sample (θ k) U (X k) i)) ∂(σ k)) / d k

/-- The right side of the pressure formula, `inf (A + α Φ)`. -/
def formula (α : ℝ) (ρ : Measure Θ) (H : Joint Θ r → ℝ) : ℝ := ⨅ p : Path r, p.A + α * value p.steps ρ H

/-- The pressure per row. -/
def perRow (α : ℝ) (ρ : Measure Θ) : (Joint Θ r → ℝ) → ℝ := pressure (fun p : Path r => p.A / α) Path.steps ρ

theorem perRow_eq {α : ℝ} (hα : 0 < α) (ρ : Measure Θ) (H : Joint Θ r → ℝ) :
    perRow α ρ H = α⁻¹ * formula α ρ H := by
  rw [formula, Real.mul_iInf_of_nonneg (inv_nonneg.mpr hα.le), perRow, pressure]
  congr 1
  funext p
  field_simp

/-- **Possible laws at fixed marks, from the pressure formula.** The rows are
standard normal, `n / d → α`, and `σ` is a rotation invariant law on frames.
The hypothesis `formula_holds` is the marked pressure formula. -/
theorem possible_laws_marked {c α : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
    (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hσ : ∀ k, Rotation.Invariant (σ k))
    {ρ : Measure Θ} [IsProbabilityMeasure ρ] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k))
    (formula_holds : ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → ∀ᵐ ω ∂μ,
      Tendsto (logZ σ H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (formula α ρ H))) :
    ∀ᵐ ω ∂μ, ∀ ν : ProbabilityMeasure (Joint Θ r), List.TFAE [
      Passes (perRow α ρ) ν,
      ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
        Tendsto (fun k => empP (sample (θ k ω) (U k) (X k ω))) atTop (𝓝 ν),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (U j)ᵀ * U j = 1) ∧
        Tendsto (fun j => empP (sample (θ (φ j) ω) (U j) (X (φ j) ω))) atTop (𝓝 ν)] := by
  have hpos : ∀ᶠ k in atTop, 0 < (d k : ℝ) ∧ (d k : ℝ) ≤ 2 / α * n k := by
    filter_upwards [hd.eventually (lt_mem_nhds (show α / 2 < α by linarith))] with k hk
    have h1 : (0:ℝ) < d k := by
      rcases Nat.eq_zero_or_pos (d k) with h | h
      · rw [h, Nat.cast_zero, div_zero] at hk; linarith
      · exact_mod_cast h
    refine ⟨h1, ?_⟩
    rw [lt_div_iff₀ h1] at hk
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]; linarith
  refine possible_laws hc hn (K := 2 / α) (by positivity) (hpos.mono fun k h => h.2) hσ
    (cost := fun p : Path r => p.A / α) (steps := Path.steps) Path.steps_good Path.steps_le hX hlaw
    fun L B H hH => ?_
  filter_upwards [formula_holds L B H hH] with ω hω
  have h1 := (hd.inv₀ hα.ne').mul hω
  rw [← perRow_eq hα] at h1
  refine h1.congr' ?_
  filter_upwards [hpos] with k hk
  have hn0 : (n k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (n k)
  have e (U : Matrix (Fin (d k)) (Fin r) ℝ) : (n k : ℝ) * avg H (θ k ω) (X k ω) U =
      ∑ i, H (sample (θ k ω) U (X k ω) i) := by rw [avg, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
  have hd0 := hk.1.ne'
  simp only [logInt, lm, if_neg hn0, logZ, e]
  field_simp

end Projection.Law
#print axioms Projection.Law.possible_laws_marked
