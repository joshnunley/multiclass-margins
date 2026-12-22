import Pursuit.Floors
import Pursuit.Crown
/-! **Values between whole numbers of rows, and small quantities.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation

/-- The linear interpolation of a sequence. -/
def tilt (F : ℕ → ℝ) (y : ℝ) : ℝ := (1 - (y - ⌊y⌋₊)) * F ⌊y⌋₊ + (y - ⌊y⌋₊) * F (⌊y⌋₊ + 1)

theorem frac_in {y : ℝ} (hy : 0 ≤ y) : 0 ≤ y - ⌊y⌋₊ ∧ y - ⌊y⌋₊ ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hy), by have := Nat.lt_floor_add_one y; linarith⟩

theorem tilt_up {F₀ F₁ : ℕ → ℝ} {g y : ℝ} (hy : 0 ≤ y) (h0 : F₀ ⌊y⌋₊ + g ≤ F₁ ⌊y⌋₊) (h1 : F₀ (⌊y⌋₊ + 1) + g ≤ F₁ (⌊y⌋₊ + 1)) : tilt F₀ y + g ≤ tilt F₁ y := by
  obtain ⟨a, b⟩ := frac_in hy
  have c := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr b)
  have d := mul_le_mul_of_nonneg_left h1 a
  rw [tilt, tilt]; linarith

theorem tilt_near {F : ℕ → ℝ} {c ε y : ℝ} (hy : 0 ≤ y) (h0 : |F ⌊y⌋₊ - c| ≤ ε) (h1 : |F (⌊y⌋₊ + 1) - c| ≤ ε) : |tilt F y - c| ≤ ε := by
  obtain ⟨a, b⟩ := frac_in hy
  have b' := sub_nonneg.mpr b
  rw [abs_le] at h0 h1 ⊢
  rw [tilt]
  constructor
  · have c := mul_le_mul_of_nonneg_left h0.1 b'
    have d := mul_le_mul_of_nonneg_left h1.1 a
    linarith
  · have c := mul_le_mul_of_nonneg_left h0.2 b'
    have d := mul_le_mul_of_nonneg_left h1.2 a
    linarith

/-- **Changes of nearly constant size.** -/
theorem tilt_step {F : ℕ → ℝ} {V ε y y' : ℝ} (hy : 0 ≤ y) (hh : y ≤ y') (ε0 : 0 ≤ ε) {J : ℕ} (hJ : ⌊y'⌋₊ ≤ ⌊y⌋₊ + J) (h : ∀ m, ⌊y⌋₊ ≤ m → m ≤ ⌊y'⌋₊ → |F (m + 1) - F m - V| ≤ ε) :
    |tilt F y' - tilt F y - (y' - y) * V| ≤ (J + 2) * ε := by
  set p := ⌊y⌋₊ with hp
  have pp : p ≤ ⌊y'⌋₊ := Nat.floor_mono hh
  let G : ℕ → ℝ := fun m => F m - m * V
  have e (z : ℝ) : tilt F z = tilt G z + z * V := by
    simp only [tilt, G]; push_cast; ring
  have st (m : ℕ) (h1 : p ≤ m) (h2 : m ≤ ⌊y'⌋₊) : |G (m + 1) - G m| ≤ ε := by
    have := h m h1 h2
    have q : G (m + 1) - G m = F (m + 1) - F m - V := by simp only [G]; push_cast; ring
    rwa [q]
  have cum (j : ℕ) (hj : p + j ≤ ⌊y'⌋₊ + 1) : |G (p + j) - G p| ≤ j * ε := by
    induction j with
    | zero => simp
    | succ j ih =>
      have a := ih (by omega)
      have b := st (p + j) (by omega) (by omega)
      have c := abs_add_le (G (p + j + 1) - G (p + j)) (G (p + j) - G p)
      rw [sub_add_sub_cancel] at c
      have d : G (p + (j + 1)) = G (p + j + 1) := rfl
      rw [d]; push_cast; linarith
  have near (m : ℕ) (h1 : p ≤ m) (h2 : m ≤ ⌊y'⌋₊ + 1) : |G m - G p| ≤ (J + 1) * ε := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    refine (cum j h2).trans (mul_le_mul_of_nonneg_right ?_ ε0)
    have : j ≤ J + 1 := by omega
    exact_mod_cast this
  have a := tilt_near (F := G) (c := G p) (hy.trans hh) (near _ pp (Nat.le_succ _)) (near _ (pp.trans (Nat.le_succ _)) le_rfl)
  have b : |tilt G y - G p| ≤ ε := tilt_near hy (by rw [← hp, sub_self, abs_zero]; exact ε0) (by rw [← hp]; exact st p le_rfl pp)
  rw [e, e]
  have c : tilt G y' + y' * V - (tilt G y + y * V) - (y' - y) * V = (tilt G y' - G p) - (tilt G y - G p) := by ring
  rw [c]
  refine (abs_sub _ _).trans ?_
  linarith

/-- The cubes fill the space. -/
theorem cube_lim (r : Type) [Fintype r] : Tendsto (fun n : ℕ => (gauss r).real (cube r (n:ℝ))) atTop (𝓝 1) := by
  have m : Monotone fun n : ℕ => cube r (n:ℝ) := fun a b h z hz α => (hz α).trans (by exact_mod_cast h)
  have u : ⋃ n : ℕ, cube r (n:ℝ) = univ := by
    refine eq_univ_of_forall fun z => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (∑ α, |z α|)
    exact ⟨n, fun α => (Finset.single_le_sum (f := fun α => |z α|) (fun _ _ => abs_nonneg _) (Finset.mem_univ α)).trans hn⟩
  have t := tendsto_measure_iUnion_atTop (μ := gauss r) m
  rw [u, measure_univ] at t
  have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp t
  rwa [ENNReal.toReal_one] at this

namespace Floor
variable {r : Type} [Fintype r] [DecidableEq r] {Y : Type} [MeasurableSpace Y] (F : Floor r Y)

theorem dim_pos (N : ℕ) : (0:ℝ) < (F.D₀ + N : ℕ) := F.sizes.d_real N
theorem dim_one (N : ℕ) : (1:ℝ) ≤ (F.D₀ + N : ℕ) := by exact_mod_cast Nat.add_pos_left F.D0 N

theorem scale_le (N : ℕ) : F.sizes.g N ≤ (F.D₀ + N : ℕ) := by
  have := Real.rpow_le_rpow_of_exponent_le (F.dim_one N) (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  rwa [Real.rpow_one] at this

theorem scale_mono (N : ℕ) : F.sizes.g N ≤ F.sizes.g (N + 1) ∧ F.sizes.g (N + 1) ≤ F.sizes.g N + F.sizes.g N / (F.D₀ + N : ℕ) := by
  have d0 := F.dim_pos N
  have e : ((F.D₀ + (N + 1) : ℕ) : ℝ) = (F.D₀ + N : ℕ) + 1 := by push_cast; ring
  have g1 : F.sizes.g (N + 1) = ((F.D₀ + N : ℕ) + 1 : ℝ) ^ (3 / 4 : ℝ) := by rw [← e]; rfl
  have g0 : F.sizes.g N = ((F.D₀ + N : ℕ) : ℝ) ^ (3 / 4 : ℝ) := rfl
  constructor
  · rw [g1, g0]; exact Real.rpow_le_rpow d0.le (by linarith) (by norm_num)
  · have f : ((F.D₀ + N : ℕ) + 1 : ℝ) = (F.D₀ + N : ℕ) * (1 + 1 / (F.D₀ + N : ℕ)) := by field_simp
    have o : (1:ℝ) ≤ 1 + 1 / (F.D₀ + N : ℕ) := le_add_of_nonneg_right (by positivity)
    have l := Real.rpow_le_rpow_of_exponent_le o (show (3 / 4 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at l
    rw [g1, f, Real.mul_rpow d0.le (by linarith), ← g0]
    refine (mul_le_mul_of_nonneg_left l (F.sizes.g_pos N).le).trans (le_of_eq (by ring))

/-- **The error of the perturbations tends to zero.** -/
theorem drift_lim (cc : ℝ) : Tendsto (fun N : ℕ => 8 * |F.sizes.g (N + 1) - F.sizes.g N| + 8 * F.sizes.g N * (9 * cc / (F.D₀ + N : ℕ)) + 4 * F.sizes.g (N + 1) * (1 / 2) ^ (N + 1)) atTop (𝓝 0) := by
  have s : Tendsto (fun N => F.sizes.g N / (F.D₀ + N : ℕ)) atTop (𝓝 0) := F.sizes.g_small
  have a : Tendsto (fun N : ℕ => 8 * |F.sizes.g (N + 1) - F.sizes.g N|) atTop (𝓝 0) := by
    have := s.const_mul 8
    rw [mul_zero] at this
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) this
    obtain ⟨h1, h2⟩ := F.scale_mono N
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]; linarith
  have b : Tendsto (fun N : ℕ => 8 * F.sizes.g N * (9 * cc / (F.D₀ + N : ℕ))) atTop (𝓝 0) := by
    have := s.const_mul (72 * cc)
    rw [mul_zero] at this
    exact this.congr fun N => by ring
  have c : Tendsto (fun N : ℕ => 4 * F.sizes.g (N + 1) * (1 / 2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have t1 := tendsto_self_mul_const_pow_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (F.D₀ : ℝ)
    have t := ((t2.add t1).const_mul 4).comp (tendsto_add_atTop_nat 1)
    rw [mul_zero, add_zero, mul_zero] at t
    refine squeeze_zero (fun N => by have := F.sizes.g_pos (N + 1); positivity) (fun N => ?_) t
    have l := mul_le_mul_of_nonneg_right (F.scale_le (N + 1)) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1 / 2) (N + 1))
    simp only [Function.comp_apply]
    push_cast at l ⊢
    linarith
  have := (a.add b).add c
  rwa [add_zero, add_zero] at this

/-- The number of rows in the next dimension. -/
theorem rows_next (N : ℕ) : F.rows N ≤ F.rows (N + 1) ∧ F.rows (N + 1) ≤ F.rows N + ⌈F.α⌉₊ := by
  have α0 := F.α0
  have e : F.α * ((F.D₀ + (N + 1) : ℕ) : ℝ) = F.α * (F.D₀ + N : ℕ) + F.α := by push_cast; ring
  constructor
  · exact Nat.floor_mono (by rw [e]; linarith)
  · have a : ((F.rows (N + 1) : ℕ) : ℝ) ≤ F.α * (F.D₀ + N : ℕ) + F.α := by
      rw [← e]; exact Nat.floor_le (mul_nonneg α0 (Nat.cast_nonneg _))
    have b := Nat.lt_floor_add_one (F.α * (F.D₀ + N : ℕ))
    have c := Nat.le_ceil F.α
    have d : ((F.rows (N + 1) : ℕ) : ℝ) < ((F.rows N + ⌈F.α⌉₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact a.trans_lt (by change _ < ((⌊F.α * (F.D₀ + N : ℕ)⌋₊ : ℕ) : ℝ) + _ + 1; linarith)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast d)

/-- The numbers of rows near the given rate. -/
theorem rows_rate {N m : ℕ} (h0 : F.rows N ≤ m) (h1 : m ≤ F.sizes.M N) : |(m : ℝ) / (F.D₀ + N : ℕ) - F.α| ≤ F.spare / (F.D₀ + N : ℕ) := by
  have d0 := F.dim_pos N
  have a : ((F.rows N : ℕ) : ℝ) ≤ F.α * (F.D₀ + N : ℕ) := Nat.floor_le (mul_nonneg F.α0 (Nat.cast_nonneg _))
  have b : F.α * (F.D₀ + N : ℕ) < (F.rows N : ℕ) + 1 := Nat.lt_floor_add_one _
  have c : ((F.rows N : ℕ) : ℝ) ≤ m := by exact_mod_cast h0
  have d : (m : ℝ) ≤ (F.rows N : ℕ) + F.spare := by exact_mod_cast h1
  have e : (1:ℝ) ≤ F.spare := by exact_mod_cast (show 1 ≤ F.spare by unfold spare; omega)
  have f : (m : ℝ) / (F.D₀ + N : ℕ) - F.α = (m - F.α * (F.D₀ + N : ℕ)) / (F.D₀ + N : ℕ) := by field_simp
  rw [f, abs_div, abs_of_pos d0]
  refine div_le_div_of_nonneg_right ?_ d0.le
  rw [abs_le]; constructor <;> linarith
end Floor
end Projection.Gibbs
#print axioms Projection.Gibbs.tilt_step
#print axioms Projection.Gibbs.cube_lim
#print axioms Projection.Gibbs.Floor.drift_lim
#print axioms Projection.Gibbs.Floor.rows_rate
