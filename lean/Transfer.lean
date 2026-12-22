import Coupling
import Rows

/-! From a realized joint transport, with a measurable selection record
for each small set, to a margin for all rows after j iterations. -/
noncomputable section
namespace Multi.Transport
open MeasureTheory
open Patch
variable {Ω : Type*} [MeasurableSpace Ω] {n d r k : ℕ}

def Small (n : ℕ) (η : ℝ) := {I : Finset (Fin n) // (I.card : ℝ) ≤ η*n}

structure Plan (Ω : Type*) [MeasurableSpace Ω] (n : ℕ) (M N b ξ η T U : ℝ) where
  μ : Measure Ω
  row : Small n η → Ω → Entry
  valid : ∀ I, ∀ᵐ i ∂μ, (row I i).Valid b
  intC : ∀ I, Integrable (fun i => (row I i).cost) μ
  intT : ∀ I, Integrable (fun i => excess M (row I i).size) μ
  intU : ∀ I, Integrable (fun i => excess N (row I i).size) μ
  intS : ∀ I, Integrable (fun i => (row I i).selected) μ
  cost : ∀ I, (∫ i, (row I i).cost ∂μ) ≤ ξ^2
  tail : ∀ I, (∫ i, excess M (row I i).size ∂μ) ≤ T
  smallTail : ∀ I, (∫ i, excess N (row I i).size ∂μ) ≤ U
  size : ∀ I, (∫ i, (row I i).selected ∂μ) ≤ η

namespace Plan
variable {M N b ξ η T U : ℝ} (A : Plan Ω n M N b ξ η T U)
def start (I : Small n η) := ∫ i, (A.row I i).residual^2 ∂A.μ
def energy (I : Small n η) := ∫ i, (A.row I i).selected*(A.row I i).y^2 ∂A.μ

theorem correction (p : Run d r) {e c₀ : ℝ}
    (small : factor M b*ξ^2+4*T ≤ e^2)
    (spread : 3*(1+factor N b)*ξ^2+15*U+3*N^2*η ≤ c₀^2)
    (localTheory : (∀ I, A.start I ≤ e^2 ∧ A.energy I ≤ c₀^2) → p.Estimates) :
    p.Estimates := by
  apply localTheory
  intro I
  obtain ⟨s,_⟩ := coupling A.μ (A.row I) (A.valid I) (A.intC I) (A.intT I) (A.intS I)
    (A.cost I) (A.tail I) (A.size I)
  obtain ⟨_,h⟩ := coupling A.μ (A.row I) (A.valid I) (A.intC I) (A.intU I) (A.intS I)
    (A.cost I) (A.smallTail I) (A.size I)
  exact ⟨s.trans small,h.trans spread⟩

theorem all_rows (p : Run d r) {e c₀ : ℝ}
    (small : factor M b*ξ^2+4*T ≤ e^2)
    (spread : 3*(1+factor N b)*ξ^2+15*U+3*N^2*η ≤ c₀^2)
    (localTheory : (∀ I, A.start I ≤ e^2 ∧ A.energy I ≤ c₀^2) → p.Estimates)
    {t t' a : ℝ} {label : Fin n → Fin k}
    {Y : Scores n k} (score : Mat d r → Scores n k)
    (target : Fits label t' Y) (ha : 0 ≤ a) (slack : 2*Real.sqrt 2*a ≤ t'-t)
    (j : ℕ) (length : Real.sqrt (n : ℝ)*(p.q^j*p.E 0) ≤ a)
    (localError : ∀ i l, l ≠ label i →
      (score (p.Q j) i (label i)-Y i (label i))^2+(score (p.Q j) i l-Y i l)^2 ≤
      (a+Real.sqrt (n : ℝ)*p.E j)^2) :
    Frame (p.Q j) ∧ Fits label t (score (p.Q j)) :=
  (A.correction p small spread localTheory).everyRow score target ha slack j length localError

end Plan
end Multi.Transport
#print axioms Multi.Transport.Plan.correction
#print axioms Multi.Transport.Plan.all_rows
