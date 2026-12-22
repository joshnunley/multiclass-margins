import Pursuit.Marked
import Pursuit.Shift
import Mathlib.MeasureTheory.Constructions.UnitInterval
/-! Schedules, compatible prices, budgets and costs, as in the section on
marked laws. Segment `j` of a schedule runs over the times from `j` to `j + 1`. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- A piecewise linear schedule with a compatible price. The covariance grows by
`a j` on segment `j`, for `j < m`. The coefficient is `lam j` there. -/
structure Sched (r : ℕ) where
  m : ℕ
  a : ℕ → Matrix (Fin r) (Fin r) ℝ
  lam : ℕ → ℝ
  final : Matrix (Fin r) (Fin r) ℝ
  psd : ∀ j, (a j).PosSemidef
  sum : ∑ j ∈ Finset.range m, a j = 1
  nonneg : ∀ j, 0 ≤ lam j
  mono : Monotone lam
  pos : final.PosDef

/-- The fraction of a segment completed after the time `x` from its start. -/
def part (x : ℝ) : ℝ := max 0 (min x 1)

namespace Sched
variable (S : Sched r)

/-- The covariance at a time. -/
def cov (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := ∑ j ∈ Finset.range S.m, part (t - j) • S.a j

/-- The inverse price `C + ∫_t λ dS`. -/
def inv (t : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  S.final + ∑ j ∈ Finset.range S.m, (S.lam j * (1 - part (t - j))) • S.a j

/-- The price. -/
def price (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := (S.inv t)⁻¹

/-- The budget `∫ K : dS`. -/
def budget : ℝ := ∑ j ∈ Finset.range S.m, ∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j).trace
end Sched

/-- Second moments of a random vector. -/
def second {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin r)) :
    Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => ∫ ω, X ω i * X ω j ∂μ

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- A process with independent Gaussian increments of the covariance of the
schedule, with a mark of law `ρ` and an independent uniform seed known at time zero. -/
structure System (S : Sched r) (ρ : Measure Θ) {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) where
  F : Filtration ℝ mΩ
  B : ℝ → Ω → EuclideanSpace ℝ (Fin r)
  mark : Ω → Θ
  seed : Ω → unitInterval
  adapted : ∀ t : ℝ, 0 ≤ t → t ≤ S.m → Measurable[F t] (B t)
  start : B 0 = 0
  law : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ S.m → μ.map (B t - B s) = gau (S.cov t - S.cov s)
  indep : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ S.m → Indep (MeasurableSpace.comap (B t - B s) inferInstance) (F s) μ
  mark_meas : Measurable[F 0] mark
  mark_law : μ.map mark = ρ
  seed_meas : Measurable[F 0] seed
  seed_law : μ.map seed = volume
  seed_indep : IndepFun mark seed μ

namespace System
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
  (Y : System S ρ μ)

/-- Second moments of what is not predicted at a time. -/
def res (D : Ω → EuclideanSpace ℝ (Fin r)) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := second μ (D - μ[D | Y.F t])

/-- The cost `K₀ : M(D) + ∫ M(D - E[D | F_t]) : dK_t`. Here `dK = λ K dS K`. -/
def cost (D : Ω → EuclideanSpace ℝ (Fin r)) : ℝ :=
  (S.price 0 * second μ D).trace +
    ∑ j ∈ Finset.range S.m, S.lam j * ∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j * S.price t * Y.res D t).trace

/-- The terminal vectors that fit `ν`. -/
def Fits (u : ℝ) (ν : Measure (Joint Θ r)) (D : Ω → EuclideanSpace ℝ (Fin r)) : Prop :=
  Measurable[Y.F S.m] D ∧ MemLp D 2 μ ∧ μ.map (fun ω => (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω) : Joint Θ r)) = ν

/-- The least cost to fit a law. -/
def least (u : ℝ) (ν : Measure (Joint Θ r)) : ℝ≥0∞ :=
  ⨅ (D : Ω → EuclideanSpace ℝ (Fin r)) (_ : Y.Fits u ν D), ENNReal.ofReal (Y.cost D)
end System

end Projection.Law
#print axioms Projection.Law.System.least
