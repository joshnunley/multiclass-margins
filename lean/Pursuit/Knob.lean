import Pursuit.Summit
import Pursuit.SceneSeries
import Pursuit.HoistFlow
/-! **The perturbations as one linear form**, and the system of rows with only the marks it needs. The
covariances of the perturbations of frames in two consecutive dimensions are close. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ}

section knobs
variable {J : Type} [Fintype J] [DecidableEq J] {N : ℕ} (s) (l : J → List (Name r)) (w x : J → ℝ)

/-- The direction of the sum of the perturbations. -/
def knob (u : St N r) : Coef (Rig.Slots N l) k := fun m p => x p.1 * (√(w p.1 * step s (trees (l p.1)) m) * vec fr (l p.1) u p.2)

theorem knob_meas : Measurable (knob (N := N) s l w x) := by
  refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun p => ?_
  exact (((measurable_pi_apply p.2).comp (vec_meas fr_meas (l p.1))).const_mul _).const_mul _

variable {s l w}

theorem knob_meet (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (hw : ∀ j, 0 ≤ w j) {d : ℕ} (hd : d ≤ k) (u u' : St N r) :
    meet d (knob s l w x u) (knob s l w x u') = ∑ j, x j ^ 2 * (w j * mono (l j) (overlap (fr u) (fr u'), code s d)) := by
  have e (m : Fin (k + 1)) : ∑ p, knob s l w x u m p * knob s l w x u' m p = ∑ j, x j ^ 2 * (w j * step s (trees (l j)) m * spins (l j) (overlap (fr u) (fr u'))) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← vec_eq, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Real.mul_self_sqrt (mul_nonneg (hw j) (step_nonneg h0 hm (trees (l j)) m))
    simp only [knob]
    linear_combination (x j ^ 2 * (vec fr (l j) u i * vec fr (l j) u' i)) * this
  have f (m : Fin (k + 1)) : (if (m:ℕ) ≤ d then ∑ p, knob s l w x u m p * knob s l w x u' m p else 0) =
      ∑ j, x j ^ 2 * (w j * (if (m:ℕ) ≤ d then step s (trees (l j)) m else 0) * spins (l j) (overlap (fr u) (fr u'))) := by
    split_ifs
    · exact e m
    · simp
  calc meet d (knob s l w x u) (knob s l w x u') = ∑ m : Fin (k + 1), ∑ j, x j ^ 2 * (w j * (if (m:ℕ) ≤ d then step s (trees (l j)) m else 0) * spins (l j) (overlap (fr u) (fr u'))) := Finset.sum_congr rfl fun m _ => f m
    _ = ∑ j, ∑ m : Fin (k + 1), x j ^ 2 * (w j * (if (m:ℕ) ≤ d then step s (trees (l j)) m else 0) * spins (l j) (overlap (fr u) (fr u'))) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => by
      rw [mono_split, ← step_level s _ hd, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      simp only
      ring

/-- The size of the perturbations. -/
def knobV (s : Fin k → ℝ) (l : J → List (Name r)) (w x : J → ℝ) : ℝ := ∑ j, x j ^ 2 * (w j * peak s (l j))

theorem knob_size (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (hw : ∀ j, 0 ≤ w j) (u : St N r) : meet k (knob s l w x u) (knob s l w x u) = knobV s l w x := by
  rw [knob_meet x h0 hm hw le_rfl, show overlap (fr u) (fr u) = 1 from fr_unit u]
  exact Finset.sum_congr rfl fun j _ => by rw [mono_split]; rfl

/-- **The rows with the perturbations.** -/
def rowband {N : ℕ} {Y : Type} [MeasurableSpace Y] (h : Pot Y r) (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (hw : ∀ j, 0 ≤ w j) (x : J → ℝ) (M : ℕ) (c : Bush (gauss (Bench M (Fin N) r (Rig.Slots N l))) k s)
    (ρ : Measure (St N r)) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν] : Band r s M (Fin N) (Rig.Slots N l) Y (St N r) where
  F := fr
  F_meas := fr_meas
  unit := fr_unit
  h := h
  W m u := pair (knob s l w x u) m
  W_meas := pair_form (knob_meas s l w x)
  e := 0
  K := √(knobV s l w x)
  K0 := Real.sqrt_nonneg _
  W_le m u := by
    rw [zero_add]
    exact pair_bound (fun i p => (coef_sq_le _ i p).trans (by rw [knob_size x h0 hm hw])) m
  h0 := h0
  c := c
  ρ := ρ
  ν := ν
end knobs

section change
variable {N n : ℕ}

/-- The products of kernels in the list. -/
abbrev list (r : Type) [Fintype r] [DecidableEq r] (s : Fin k → ℝ) (n : ℕ) (j : Fin n) : List (Name r) := (names r s j).1

/-- The weights of the kernels. -/
def wts (r : Type) [Fintype r] [DecidableEq r] (s : Fin k → ℝ) (g : ℝ) (n : ℕ) (j : Fin n) : ℝ := g * heft r s j / peak s (names r s j).1

theorem wts_nonneg {g : ℝ} (g0 : 0 ≤ g) (j : Fin n) : 0 ≤ wts r s g n j := div_nonneg (mul_nonneg g0 (heft_pos _).le) (names r s j).2.le

theorem geom_half (n : ℕ) : ∑ j : Fin n, (1 / 2 : ℝ) ^ (j:ℕ) ≤ 2 := by
  rcases n with _ | n
  · simp
  · exact geom_sum n

theorem mono_lip (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (l : List (Name r)) {R R' : Mat r} (hR : ‖R‖ ≤ 1) (hR' : ‖R'‖ ≤ 1) (d : ℕ) : |mono l (R, code s d) - mono l (R', code s d)| ≤ steep l * ‖R - R'‖ := by
  rw [mono_split, mono_split, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg (code_nonneg h0 d) _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (code_nonneg h0 d) (code_le h1 d))).trans (spins_lip l hR hR')

/-- **The covariances of the perturbations in two dimensions.** -/
theorem knob_drag (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) {g g' : ℝ} (g0 : 0 ≤ g) (gg : 0 ≤ g') {N' : ℕ} (u u' : St N r) (v v' : St N' r) {d : ℕ} (hd : d ≤ k) :
    |meet d (knob s (list r s (n + 1)) (wts r s g' (n + 1)) (fun j => x j) v) (knob s (list r s (n + 1)) (wts r s g' (n + 1)) (fun j => x j) v') -
        meet d (knob s (list r s n) (wts r s g n) (fun j => x j) u) (knob s (list r s n) (wts r s g n) (fun j => x j) u')| ≤
      8 * |g' - g| + 8 * g * ‖(fr v)ᵀ * fr v' - (fr u)ᵀ * fr u'‖ + 4 * g' * (1 / 2) ^ n := by
  rw [knob_meet _ h0 hm (wts_nonneg gg) hd, knob_meet _ h0 hm (wts_nonneg g0) hd, Fin.sum_univ_castSucc]
  set R := overlap (fr v) (fr v')
  set R' := overlap (fr u) (fr u')
  have nR : ‖R‖ ≤ 1 := overlap_norm (fr_unit _) (fr_unit _)
  have nR' : ‖R'‖ ≤ 1 := overlap_norm (fr_unit _) (fr_unit _)
  change |_ - _| ≤ 8 * |g' - g| + 8 * g * ‖R - R'‖ + _
  have x2 (i : ℕ) : 0 ≤ x i ^ 2 ∧ x i ^ 2 ≤ 4 := ⟨sq_nonneg _, by nlinarith [(hx i).1, (hx i).2]⟩
  have big (j : ℕ) (N : ℕ) (a a' : St N r) : |heft r s j / peak s (names r s j).1 * mono (names r s j).1 (overlap (fr a) (fr a'), code s d)| ≤ (1 / 2) ^ j := by
    have p := (names r s j).2
    rw [abs_mul, abs_of_nonneg (div_nonneg (heft_pos _).le p.le), div_mul_eq_mul_div, div_le_iff₀ p]
    exact mul_le_mul (heft_le j) (mono_le h0 hm (fr_unit a) (fr_unit a') _ hd) (abs_nonneg _) (by positivity)
  have one (j : Fin n) : |x j ^ 2 * (wts r s g' (n + 1) j.castSucc * mono (list r s (n + 1) j.castSucc) (R, code s d)) - x j ^ 2 * (wts r s g n j * mono (list r s n j) (R', code s d))| ≤
      (4 * |g' - g| + 4 * (g * ‖R - R'‖)) * (1 / 2) ^ (j:ℕ) := by
    set m := mono (names r s j).1 (R, code s d) with hmm
    set m' := mono (names r s j).1 (R', code s d) with hmm'
    set q := heft r s j / peak s (names r s j).1 with hq
    have q0 : 0 ≤ q := div_nonneg (heft_pos _).le (names r s j).2.le
    have e : x j ^ 2 * (wts r s g' (n + 1) j.castSucc * mono (list r s (n + 1) j.castSucc) (R, code s d)) - x j ^ 2 * (wts r s g n j * mono (list r s n j) (R', code s d)) =
        x j ^ 2 * ((g' - g) * (q * m) + g * (q * (m - m'))) := by
      change x j ^ 2 * (g' * heft r s j / peak s (names r s j).1 * m) - x j ^ 2 * (g * heft r s j / peak s (names r s j).1 * m') = _
      rw [hq]; ring
    have a1 : |q * m| ≤ (1 / 2) ^ (j:ℕ) := big j _ v v'
    have a2 : |q * (m - m')| ≤ ‖R - R'‖ * (1 / 2) ^ (j:ℕ) := by
      rw [abs_mul, abs_of_nonneg q0]
      calc q * |m - m'| ≤ q * (steep (names r s j).1 * ‖R - R'‖) := mul_le_mul_of_nonneg_left (mono_lip h0 h1 _ nR nR' d) q0
        _ = q * steep (names r s j).1 * ‖R - R'‖ := by ring
        _ ≤ (1 / 2) ^ (j:ℕ) * ‖R - R'‖ := mul_le_mul_of_nonneg_right (heft_steep _) (norm_nonneg _)
        _ = _ := mul_comm _ _
    rw [e, abs_mul, abs_of_nonneg (x2 j).1]
    have a3 : |(g' - g) * (q * m) + g * (q * (m - m'))| ≤ (|g' - g| + g * ‖R - R'‖) * (1 / 2) ^ (j:ℕ) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (g' - g), abs_mul g, abs_of_nonneg g0, add_mul, mul_assoc g]
      exact add_le_add (mul_le_mul_of_nonneg_left a1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left a2 g0)
    calc _ ≤ 4 * ((|g' - g| + g * ‖R - R'‖) * (1 / 2) ^ (j:ℕ)) := mul_le_mul (x2 j).2 a3 (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have last : |x (Fin.last n : Fin (n + 1)) ^ 2 * (wts r s g' (n + 1) (Fin.last n) * mono (list r s (n + 1) (Fin.last n)) (R, code s d))| ≤ 4 * g' * (1 / 2) ^ n := by
    have e : wts r s g' (n + 1) (Fin.last n) * mono (list r s (n + 1) (Fin.last n)) (R, code s d) = g' * (heft r s n / peak s (names r s n).1 * mono (names r s n).1 (R, code s d)) := by
      change g' * heft r s n / peak s (names r s n).1 * mono (names r s n).1 (R, code s d) = _
      ring
    rw [e, abs_mul, abs_of_nonneg (x2 _).1, abs_mul, abs_of_nonneg gg]
    have b := big n _ v v'
    calc _ ≤ 4 * (g' * (1 / 2) ^ n) := mul_le_mul (x2 _).2 (mul_le_mul_of_nonneg_left b gg) (mul_nonneg gg (abs_nonneg _)) (by norm_num)
      _ = _ := by ring
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => one j).trans ?_)) last)
  rw [← Finset.mul_sum]
  have c0 : 0 ≤ 4 * |g' - g| + 4 * (g * ‖R - R'‖) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (geom_half n) c0]
end change
end Projection.Gibbs
#print axioms Projection.Gibbs.rowband
#print axioms Projection.Gibbs.knob_drag
