import Pursuit.RigRow
import Pursuit.SeriesFit
import Pursuit.TrackAvg
/-! **The interpolating systems as a sequence.** The number of rows is of the order of the dimension.
The perturbation has size `d ^ (3/4)`, between the fluctuations and the dimension. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

/-- The dimensions and the numbers of rows. -/
structure Sizes where
  d : ℕ → ℕ
  M : ℕ → ℕ
  d_pos : ∀ N, 0 < d N
  M_pos : ∀ N, 0 < M N
  K : ℝ
  M_le : ∀ N, (M N : ℝ) ≤ K * d N
  grow : Tendsto d atTop atTop

namespace Sizes
variable (z : Sizes)

theorem K0 : 0 ≤ z.K := by
  have h := z.M_le 0
  have h1 : (0:ℝ) < z.d 0 := Nat.cast_pos.mpr (z.d_pos 0)
  have h2 : (0:ℝ) ≤ z.M 0 := Nat.cast_nonneg _
  by_contra hn
  nlinarith

/-- The size of the perturbation. -/
def g (N : ℕ) : ℝ := (z.d N : ℝ) ^ (3 / 4 : ℝ)

theorem d_real (N : ℕ) : (0:ℝ) < z.d N := Nat.cast_pos.mpr (z.d_pos N)

theorem g_pos (N : ℕ) : 0 < z.g N := Real.rpow_pos_of_pos (z.d_real N) _

theorem d_grow : Tendsto (fun N => (z.d N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp z.grow

theorem g_grow : Tendsto z.g atTop atTop := (tendsto_rpow_atTop (by norm_num)).comp z.d_grow

theorem power_small {p : ℝ} (hp : 0 < p) : Tendsto (fun N => (z.d N : ℝ) ^ (-p)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hp).comp z.d_grow

/-- The perturbation is small compared with the dimension. -/
theorem g_small : Tendsto (fun N => z.g N / z.d N) atTop (𝓝 0) := by
  refine (z.power_small (p := 1 / 4) (by norm_num)).congr fun N => ?_
  have h := z.d_real N
  have e := Real.rpow_sub h (3 / 4) 1
  rw [Real.rpow_one] at e
  rw [g, ← e]; norm_num

theorem root_small (C : ℝ) : Tendsto (fun N => C * √(z.d N) / z.g N) atTop (𝓝 0) := by
  have t := (z.power_small (p := 1 / 4) (by norm_num)).const_mul C
  rw [mul_zero] at t
  refine t.congr fun N => ?_
  have h := z.d_real N
  have e := Real.rpow_sub h (1 / 2) (3 / 4)
  rw [g, Real.sqrt_eq_rpow, mul_div_assoc, ← e]; norm_num
end Sizes

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} (P : Rig r k) (X : Type) [Fintype X] {Y : Type} [MeasurableSpace Y]

/-- **The sequence of interpolating systems** with the angle as a parameter. -/
def series (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Pot Y r) (ν : Measure Y) [IsProbabilityMeasure ν] (z : Sizes)
    (E : ∀ N, Finset (Fin (z.M N))) (σ : ∀ N, Measure (St (z.d N) r)) [∀ N, IsProbabilityMeasure (σ N)] : Series r s ℝ where
  h0 := h0
  h1 := h1
  hm := hm
  d := z.d
  ι N := Site (z.M N) (z.d N) r X
  Y _ := Y
  ν _ := ν
  M := z.M
  M_pos := z.M_pos
  U N := St (z.d N) r
  ρ := σ
  F _ := fr
  F_meas _ := fr_meas
  unit _ := fr_unit
  core N θ := P.core X (z.d N) θ h (E N)
  meas N := P.net_meas h (E N)
  g := z.g
  g_pos := z.g_pos
  b N := ((2 * h.b + 1 + Fintype.card r * h.L) * √z.K + √P.vol + 1) * √(z.d N)
  size N θ := by
    have hd := z.d_real N
    have d1 : 1 ≤ √(z.d N) := by
      rw [Real.one_le_sqrt]
      exact_mod_cast z.d_pos N
    have m : √(z.M N) ≤ √z.K * √(z.d N) := by
      rw [← Real.sqrt_mul z.K0]
      exact Real.sqrt_le_sqrt (z.M_le N)
    have v : √(z.d N * P.vol) = √P.vol * √(z.d N) := by rw [Real.sqrt_mul hd.le, mul_comm]
    have c : 0 ≤ Fintype.card r * h.L := mul_nonneg (Nat.cast_nonneg _) h.L0
    have b := h.b0
    change (2 * h.b + 1) * √(z.M N) + (Fintype.card r * h.L * √(z.M N) + √(z.d N * P.vol) + 1) ≤ _
    rw [v]
    have a := mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * h.b + 1 + Fintype.card r * h.L by linarith)
    linarith
  grow := z.g_grow
  small := z.root_small _
end Rig
end Projection.Gibbs
#print axioms Projection.Gibbs.Rig.series
#print axioms Projection.Gibbs.Sizes.g_small
