import Pursuit.RaiseStep
/-! **The error of the change of dimension.** It is at most a constant times the sum of the small
quantities. The constant depends only on the cutoff and on bounds of the paths. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation

/-- The factor of the averages at a given cutoff. -/
def swell (ρ L R b P q : ℝ) : ℝ := Real.exp (4 * ((R ^ 2 * P + 1) + 7 * (q * (ρ * (ρ * (L * (R ^ 2 * (1 + ρ) + 1) * L))) + (1 + R ^ 2 * (ρ * (ρ * b))))) * (Real.pi / 2))

/-- The constant for the error at a given cutoff. -/
def dues (ρ L τ R b P q : ℝ) : ℝ :=
  (2 + q * (ρ * (ρ * (L * L))) + q * (ρ * (ρ * (τ * (R ^ 2 * (1 + ρ) * (swell ρ L R b P q + 1))))) + R ^ 2 * (1 + ρ) + R ^ 2 * (ρ * (b * (swell ρ L R b P q + 2)))) * (Real.pi / 2)

namespace Raise
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {N m n : ℕ} {Y : Type} [MeasurableSpace Y] (S : Raise r s N m n Y) [Nonempty (St N r)] [Nonempty (St (N + 1) r)]
  (c : Bush (gauss S.Marks) k s)

theorem ε0 : 0 ≤ S.ε := by
  have := S.g0; have := S.gg; have := S.cc0
  unfold ε; positivity

theorem η0 : 0 ≤ S.η := by
  have := S.δ0; have := S.cc0
  unfold η; positivity

/-- The error of the overlaps. -/
def spill (_ : Raise r s N m n Y) (R : ℝ) : ℝ := Fintype.card r * (Fintype.card r * ((R ^ 2 * (1 + Fintype.card r) + 1) / N))

/-- **The error is small.** -/
theorem loss_le (t : Sharp S.h) {b δ' D P q : ℝ} (b0 : 0 ≤ b) (δ'0 : 0 ≤ δ') (D0 : 0 ≤ D) (hP : size1 (S.Q - trail S.A k) ≤ P) (hq : (m / N : ℝ) ≤ q) (ε1 : S.ε ≤ 1) (η1 : S.η ≤ 1) :
    S.loss c t b δ' D ≤ dues (Fintype.card r) S.h.L t.toll S.R b P q * (S.ε + S.η + D + S.spill S.R + δ') := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr S.N0
  have L0 := S.h.L0
  have τ0 : 0 ≤ t.toll := t.toll_nonneg
  have ε0 := S.ε0
  have η0 := S.η0
  have q' : (0:ℝ) ≤ m / N := by positivity
  have q0 : 0 ≤ q := q'.trans hq
  have P0 : 0 ≤ P := (size1_nonneg _).trans hP
  set ρ : ℝ := (Fintype.card r : ℝ) with hρ
  have ρ0 : 0 ≤ ρ := Nat.cast_nonneg _
  set G : ℝ := S.R ^ 2 * (1 + ρ) with hG
  have G0 : 0 ≤ G := by positivity
  have gG : (S.hoist c).girth = G := rfl
  set e : ℝ := S.spill S.R with he
  have e0 : 0 ≤ e := by rw [he, spill]; positivity
  have se : (S.hoist c).slip N S.η ≤ e := by
    rw [Hoist.slip, gG, he, spill]
    gcongr
  have s0 : 0 ≤ (S.hoist c).slip N S.η := by rw [Hoist.slip, gG]; positivity
  set B : ℝ := swell ρ S.h.L S.R b P q with hB
  have B0 : 0 < B := Real.exp_pos _
  have bB : (S.hoist c).boost (m / N) S.η S.ε b ≤ B := by
    rw [hB, Hoist.boost, swell]
    refine Real.exp_le_exp.mpr ?_
    have l : (S.hoist c).lone S.ε ≤ S.R ^ 2 * P + 1 := add_le_add (mul_le_mul_of_nonneg_left hP (sq_nonneg _)) ε1
    have p : (S.hoist c).pairs (m / N) S.η S.ε b ≤ q * (ρ * (ρ * (S.h.L * (S.R ^ 2 * (1 + ρ) + 1) * S.h.L))) + (1 + S.R ^ 2 * (ρ * (ρ * b))) := by
      refine add_le_add ?_ (add_le_add ε1 le_rfl)
      change (m / N : ℝ) * (ρ * (ρ * (S.h.L * (G + S.η) * S.h.L))) ≤ q * (ρ * (ρ * (S.h.L * (G + 1) * S.h.L)))
      gcongr
    have pi0 := Real.pi_pos
    have h : 2 * ((2:ℕ):ℝ) * ((S.hoist c).lone S.ε + (2 * ((2:ℕ):ℝ) + 3) * (S.hoist c).pairs (m / N) S.η S.ε b) ≤
        4 * ((S.R ^ 2 * P + 1) + 7 * (q * (ρ * (ρ * (S.h.L * (S.R ^ 2 * (1 + ρ) + 1) * S.h.L))) + (1 + S.R ^ 2 * (ρ * (ρ * b))))) := by
      push_cast; linarith
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have bb : 0 < (S.hoist c).boost (m / N) S.η S.ε b := Real.exp_pos _
  set D' : ℝ := (S.hoist c).boost (m / N) S.η S.ε b * (D + (S.hoist c).slip N S.η) + (S.hoist c).slip N S.η with hD'
  set T : ℝ := S.ε + S.η + D + e + δ' with hT
  have T0 : 0 ≤ T := by positivity
  have d1 : D' ≤ (B + 1) * T := by
    have a := mul_le_mul bB (add_le_add (le_refl D) se) (add_nonneg D0 s0) B0.le
    have a2 : B * (D + e) ≤ B * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) B0.le
    have a3 : e ≤ T := by rw [hT]; linarith
    rw [hD', add_mul, one_mul]; linarith
  have d0 : 0 ≤ D' := by rw [hD']; positivity
  have c1 : 2 * S.ε ≤ 2 * T := by rw [hT]; linarith
  have c2 : (m / N : ℝ) * (ρ * (ρ * (S.h.L * S.η * S.h.L))) ≤ q * (ρ * (ρ * (S.h.L * S.h.L))) * T := by
    have a : (m / N : ℝ) * (ρ * (ρ * (S.h.L * S.η * S.h.L))) ≤ q * (ρ * (ρ * (S.h.L * T * S.h.L))) := by
      have : S.η ≤ T := by rw [hT]; linarith
      gcongr
    exact a.trans (le_of_eq (by ring))
  have c3 : (m / N : ℝ) * (ρ * (ρ * (t.toll * (G * D')))) ≤ q * (ρ * (ρ * (t.toll * (G * (B + 1))))) * T := by
    have a : (m / N : ℝ) * (ρ * (ρ * (t.toll * (G * D')))) ≤ q * (ρ * (ρ * (t.toll * (G * ((B + 1) * T))))) := by gcongr
    exact a.trans (le_of_eq (by ring))
  have c4 : G * δ' ≤ G * T := mul_le_mul_of_nonneg_left (by rw [hT]; linarith) G0
  have c5 : S.R ^ 2 * (ρ * (b * (D' + (S.hoist c).slip N S.η))) ≤ S.R ^ 2 * (ρ * (b * (B + 2))) * T := by
    have a3 : e ≤ T := by rw [hT]; linarith
    have a : S.R ^ 2 * (ρ * (b * (D' + (S.hoist c).slip N S.η))) ≤ S.R ^ 2 * (ρ * (b * ((B + 1) * T + T))) := by
      have := se.trans a3
      gcongr
    exact a.trans (le_of_eq (by ring))
  have pi0 := Real.pi_pos
  have f : (S.hoist c).toil t (m / N) S.η S.ε b δ' ((S.hoist c).slip N S.η) D' ≤
      (2 + q * (ρ * (ρ * (S.h.L * S.h.L))) + q * (ρ * (ρ * (t.toll * (G * (B + 1))))) + G + S.R ^ 2 * (ρ * (b * (B + 2)))) * T := by
    change 2 * S.ε + ((m / N : ℝ) * (ρ * (ρ * (S.h.L * S.η * S.h.L))) + (m / N : ℝ) * (ρ * (ρ * (t.toll * (G * D')))) + G * δ' + S.R ^ 2 * (ρ * (b * (D' + (S.hoist c).slip N S.η)))) ≤ _
    linarith
  rw [loss, dues]
  refine (mul_le_mul_of_nonneg_right f (by positivity)).trans (le_of_eq ?_)
  ring
end Raise
end Projection.Gibbs
#print axioms Projection.Gibbs.Raise.loss_le
