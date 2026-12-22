import Pursuit.RigSeries
import Pursuit.MarchSlope
/-! **The systems of a sequence as single systems.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} (P : Rig r k) (X : Type) [Fintype X] {Y : Type} [MeasurableSpace Y]
  (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Pot Y r) (ν : Measure Y) [IsProbabilityMeasure ν] (z : Sizes)
  (E : ∀ N, Finset (Fin (z.M N))) (σ : ∀ N, Measure (St (z.d N) r)) [∀ N, IsProbabilityMeasure (σ N)]

/-- One system of the sequence. -/
def scene (N : ℕ) (w : ℝ × (ℕ → ℝ)) : Scene r s (z.M N) (z.d N) X Y (Fin (N + 1)) where
  P := P
  θ := w.1
  h := h
  h0 := h0
  hm := hm
  l j := (names r s j).1
  V j := z.g N * heft r s j
  hV _ := mul_pos (z.g_pos N) (heft_pos _)
  hl j := (names r s j).2
  x j := w.2 j
  c := tree h0 h1 hm _
  ρ := σ N
  ν := ν

theorem scene_sys (N : ℕ) (w : ℝ × (ℕ → ℝ)) : (P.series X h0 h1 hm h ν z E σ).sys N w.1 = (P.scene X h0 h1 hm h ν z σ N w).sys (E N) := rfl

theorem scene_level (N : ℕ) (w : ℝ × (ℕ → ℝ)) : (P.series X h0 h1 hm h ν z E σ).level N w = (P.scene X h0 h1 hm h ν z σ N w).level (E N) := rfl

theorem scene_turn (N : ℕ) (w : ℝ × (ℕ → ℝ)) (θ : ℝ) : (P.scene X h0 h1 hm h ν z σ N w).turn θ = P.scene X h0 h1 hm h ν z σ N (θ, w.2) := rfl

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

theorem scene_law (N : ℕ) (w : ℝ × (ℕ → ℝ)) : (P.series X h0 h1 hm h ν z E σ).law N w = (P.scene X h0 h1 hm h ν z σ N w).sheet h1 (E N) := rfl

omit [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
/-- The perturbations are small. -/
theorem scene_wave (N : ℕ) {w : ℝ × (ℕ → ℝ)} (hw : ∀ i, w.2 i ∈ Ioc (1:ℝ) 2) : (P.scene X h0 h1 hm h ν z σ N w).wave ≤ 8 * z.g N := by
  have g0 := z.g_pos N
  have a : (P.scene X h0 h1 hm h ν z σ N w).wave ≤ ∑ j : Fin (N + 1), 4 * (z.g N * (1 / 2 : ℝ) ^ (j:ℕ)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    change w.2 j ^ 2 * (z.g N * heft r s j / peak s (names r s j).1 * steep (names r s j).1) ≤ _
    have e : z.g N * heft r s j / peak s (names r s j).1 * steep (names r s j).1 = z.g N * (heft r s j / peak s (names r s j).1 * steep (names r s j).1) := by ring
    have q := hw j
    have p : 0 ≤ heft r s j / peak s (names r s j).1 * steep (names r s j).1 := mul_nonneg (div_nonneg (heft_pos _).le (names r s j).2.le) (steep_nonneg _)
    rw [e]
    exact mul_le_mul (by nlinarith [q.1, q.2]) (mul_le_mul_of_nonneg_left (heft_steep _) g0.le) (mul_nonneg g0.le p) (by norm_num)
  refine a.trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  nlinarith [geom_sum N]

omit [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] in
/-- **The change of the unperturbed level** between the two ends. -/
theorem scene_change (N : ℕ) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) :
    (P.series X h0 h1 hm h ν z E σ).ground N (Real.pi / 2) + z.d N * P.vol / 2 ≤ (P.series X h0 h1 hm h ν z E σ).ground N 0 + 32 * z.g N -
      ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * (P.scene X h0 h1 hm h ν z σ N (θ, x)).av (E N) 2 fun ω q => (P.scene X h0 h1 hm h ν z σ N (θ, x)).chord (E N) ω (q 0) (q 1) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have a := ((P.scene X h0 h1 hm h ν z σ N (0, x)).slope (E N)).2
  have b := abs_le.mp ((P.series X h0 h1 hm h ν z E σ).level_near N (w := (Real.pi / 2, x)) hx)
  have c := abs_le.mp ((P.series X h0 h1 hm h ν z E σ).level_near N (w := (0, x)) hx)
  change (P.series X h0 h1 hm h ν z E σ).level N (Real.pi / 2, x) + z.d N * P.vol / 2 = (P.series X h0 h1 hm h ν z E σ).level N (0, x) - _ at a
  have g : (P.series X h0 h1 hm h ν z E σ).g N = z.g N := rfl
  rw [g] at b c
  simp only [scene_turn] at a
  linarith [b.1, c.2]
end Rig
end Projection.Gibbs
#print axioms Projection.Gibbs.Rig.scene_law
#print axioms Projection.Gibbs.Rig.scene_change
