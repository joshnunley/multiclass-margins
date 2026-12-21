import Polar

/-! Iterating the local bounds without assuming the iterates stay
in the neighborhood. E denotes the normalized residual and P a bound
on the accumulated movement. -/
noncomputable section
namespace Multi.Patch
variable {d r : ℕ}
open Matrix

structure Run (d r : ℕ) where
  Q : ℕ → Mat d r
  G : ℕ → Mat d r
  E : ℕ → ℝ
  P : ℕ → ℝ
  b : ℝ
  q : ℝ
  C : ℝ
  c : ℝ
  t : ℝ
  L : ℝ
  M : ℝ

namespace Run
variable (p : Run d r)

def eH (i : ℕ) := energy (tangent (p.Q i) (p.G i))
def dx (i : ℕ) := p.P (i+1)-p.P i

structure LocalBound (i : ℕ) : Prop where
  sparse : (p.c*p.E i)^2 ≤ energy (p.G i)
  removed : energy ((p.Q i)ᵀ * p.G i) ≤ (p.c*p.E i/2)^2
  movement : (p.dx i)^2 ≤ 4*p.t^2*p.eH i
  distance : p.dx i ≤ p.C*p.E i
  taylor : p.E (i+1)^2/2 ≤ p.E i^2/2 - p.t*p.eH i +
      p.M*p.t^2*p.eH i/2 + p.L^2*p.dx i^2/2

structure Estimates : Prop where
  frame : Frame (p.Q 0)
  algorithm : ∀ i, p.Q (i+1)=next (p.Q i) (p.G i) p.t
  positive : 0 ≤ p.t
  low : 0 ≤ p.q
  high : p.q < 1
  coefficient : 0 ≤ p.C
  scale : p.t*(p.M+4*p.L^2) ≤ 1
  rate : 1-p.t*p.c^2/4 ≤ p.q^2
  start : p.P 0=0
  nn : ∀ i, 0 ≤ p.E i
  small : p.C*p.E 0 ≤ (1-p.q)*p.b
  bounds : ∀ i, p.P i ≤ p.b → p.LocalBound i

variable {p}

theorem Estimates.step (h : p.Estimates) {i : ℕ} (hi : p.P i ≤ p.b) :
    p.E (i+1) ≤ p.q*p.E i ∧ p.P (i+1) ≤ p.P i + p.C*p.E i := by
  have hl := h.bounds i hi
  have f := frames p.Q p.G p.t h.frame h.algorithm i
  have low := tangent_bound f (p.G i) hl.sparse hl.removed
  have drop := descent h.positive h.scale ((sq_nonneg _).trans low) hl.movement hl.taylor
  exact ⟨contraction (h.nn i) h.low h.positive low h.rate drop,
    sub_le_iff_le_add'.mp hl.distance⟩

theorem Estimates.iterate (h : p.Estimates) (j : ℕ) :
    Frame (p.Q j) ∧ p.P j ≤ p.b ∧ p.E j ≤ p.q^j*p.E 0 ∧
      (1-p.q)*p.P j+p.C*p.E j ≤ p.C*p.E 0 :=
  ⟨frames p.Q p.G p.t h.frame h.algorithm j,
   repair _ _ h.coefficient h.low h.high h.start h.nn h.small (fun _ hi => h.step hi) j⟩

end Run
end Multi.Patch
#print axioms Multi.Patch.Run.Estimates.step
#print axioms Multi.Patch.Run.Estimates.iterate
