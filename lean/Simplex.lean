import Pursuit.Flow
import Normal
/-! The regular simplex of score directions, and the nearest point of a margin cone.
The nearest point is explicit: raise the correct score by `lift` and cut every
other score at the raised level minus the margin. -/
open Set Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Multi
open Projection.Law (Ev)
variable {r : ℕ}

/-- The centered coordinate vectors `e_ℓ - 1/k` in orthonormal coordinates of the
hyperplane with coordinate sum zero, for `k = r + 1` classes. -/
structure Simplex (r : ℕ) where
  v : Fin (r + 1) → Ev r
  gram : ∀ i j, ⟪v i, v j⟫ = (if i = j then 1 else 0) - 1 / ((r:ℝ) + 1)

namespace Simplex
variable (Δ : Simplex r)

/-- The direction of one pairwise comparison. -/
def dir (l j : Fin (r + 1)) : Ev r := Δ.v l - Δ.v j

theorem dir_inner {l i j : Fin (r + 1)} (hi : i ≠ l) (hj : j ≠ l) :
    ⟪Δ.dir l i, Δ.dir l j⟫ = 1 + if i = j then 1 else 0 := by
  simp only [dir, inner_sub_left, inner_sub_right, Δ.gram, if_pos, if_neg hi, if_neg hj.symm]
  ring

theorem dir_vertex {l j : Fin (r + 1)} (hj : j ≠ l) : ⟪Δ.dir l j, Δ.v l⟫ = 1 := by
  rw [dir, inner_sub_left, Δ.gram, Δ.gram, if_pos rfl, if_neg hj]; ring

theorem dir_sq {l j : Fin (r + 1)} (hj : j ≠ l) : ‖Δ.dir l j‖ ^ 2 = 2 := by
  rw [← real_inner_self_eq_norm_sq, Δ.dir_inner hj hj]; norm_num

theorem dir_norm {l j : Fin (r + 1)} (hj : j ≠ l) : ‖Δ.dir l j‖ = Real.sqrt 2 := by
  rw [← Δ.dir_sq hj, Real.sqrt_sq (norm_nonneg _)]

theorem vertex_sq (l : Fin (r + 1)) : ‖Δ.v l‖ ^ 2 = 1 - 1 / ((r:ℝ) + 1) := by
  rw [← real_inner_self_eq_norm_sq, Δ.gram, if_pos rfl]

theorem vertex_le (l : Fin (r + 1)) : ‖Δ.v l‖ ≤ 1 := by
  have h := Δ.vertex_sq l
  have : 0 ≤ 1 / ((r:ℝ) + 1) := by positivity
  nlinarith [norm_nonneg (Δ.v l)]

/-- The outputs at which class `l` beats every other class by the margin `t`. -/
def cone (l : Fin (r + 1)) (t : ℝ) : Set (Ev r) := {y | ∀ j, j ≠ l → t ≤ ⟪y, Δ.dir l j⟫}

/-- The amount by which one comparison fails. It is negative when the comparison has room. -/
def gap (t : ℝ) (l : Fin (r + 1)) (z : Ev r) (j : Fin (r + 1)) : ℝ := t - ⟪z, Δ.dir l j⟫

/-- The balance that determines the raise of the correct score. -/
def bal (t : ℝ) (l : Fin (r + 1)) (z : Ev r) (a : ℝ) : ℝ := ∑ j ∈ univ.erase l, max (Δ.gap t l z j - a) 0

variable {t : ℝ} {l : Fin (r + 1)}

theorem bal_anti (z : Ev r) : Antitone (Δ.bal t l z) := fun _ _ h =>
  Finset.sum_le_sum fun _ _ => max_le_max (by linarith) le_rfl

theorem bal_nonneg (z : Ev r) (a : ℝ) : 0 ≤ Δ.bal t l z a := Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem bal_cont (z : Ev r) : Continuous (Δ.bal t l z) := by unfold bal; fun_prop

theorem lift_exists (z : Ev r) : ∃ a, Δ.bal t l z a = a := by
  have h := intermediate_value_Icc (f := fun a => a - Δ.bal t l z a) (a := 0) (b := Δ.bal t l z 0)
    (Δ.bal_nonneg z 0) (by have := Δ.bal_cont (t := t) (l := l) z; fun_prop)
  obtain ⟨a, _, ha⟩ := h (show (0:ℝ) ∈ _ from ⟨by linarith [Δ.bal_nonneg (t := t) (l := l) z 0],
    by linarith [Δ.bal_anti (t := t) (l := l) z (Δ.bal_nonneg (t := t) (l := l) z 0)]⟩)
  exact ⟨a, by simp only at ha; linarith⟩

/-- The raise of the correct score. -/
def lift (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : ℝ := (Δ.lift_exists (t := t) (l := l) z).choose

theorem lift_eq (z : Ev r) : Δ.bal t l z (Δ.lift t l z) = Δ.lift t l z := (Δ.lift_exists z).choose_spec

theorem lift_nonneg (z : Ev r) : 0 ≤ Δ.lift t l z := by rw [← Δ.lift_eq z]; exact Δ.bal_nonneg z _

theorem lift_le {z : Ev r} {a : ℝ} (h : Δ.bal t l z a ≤ a) : Δ.lift t l z ≤ a := by
  by_contra! hlt
  have := Δ.bal_anti (t := t) (l := l) z hlt.le
  rw [Δ.lift_eq] at this; linarith

theorem le_lift {z : Ev r} {a : ℝ} (h : a ≤ Δ.bal t l z a) : a ≤ Δ.lift t l z := by
  by_contra! hlt
  have := Δ.bal_anti (t := t) (l := l) z hlt.le
  rw [Δ.lift_eq] at this; linarith

theorem lift_unique {z : Ev r} {a : ℝ} (h : Δ.bal t l z a = a) : Δ.lift t l z = a :=
  le_antisymm (Δ.lift_le h.le) (Δ.le_lift h.ge)

/-- The sign of a wall says whether the comparison is active at the nearest point. -/
def wall (t : ℝ) (l : Fin (r + 1)) (z : Ev r) (j : Fin (r + 1)) : ℝ := Δ.gap t l z j - Δ.lift t l z

/-- The multiplier of a comparison. -/
def mul (t : ℝ) (l : Fin (r + 1)) (z : Ev r) (j : Fin (r + 1)) : ℝ := max (Δ.wall t l z j) 0

theorem mul_nonneg (z : Ev r) (j : Fin (r + 1)) : 0 ≤ Δ.mul t l z j := le_max_right _ _

theorem mul_sum (z : Ev r) : ∑ j ∈ univ.erase l, Δ.mul t l z j = Δ.lift t l z := Δ.lift_eq z

/-- The displacement to the nearest point. -/
def push (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : Ev r := ∑ j ∈ univ.erase l, Δ.mul t l z j • Δ.dir l j

/-- The nearest point. -/
def near (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : Ev r := z + Δ.push t l z

theorem push_dir (z : Ev r) {j : Fin (r + 1)} (hj : j ≠ l) : ⟪Δ.push t l z, Δ.dir l j⟫ = Δ.lift t l z + Δ.mul t l z j := by
  rw [push, sum_inner]
  have h (i) (hi : i ∈ univ.erase l) : ⟪Δ.mul t l z i • Δ.dir l i, Δ.dir l j⟫ = Δ.mul t l z i + if i = j then Δ.mul t l z i else 0 := by
    rw [real_inner_smul_left, Δ.dir_inner (Finset.ne_of_mem_erase hi) hj]; split_ifs <;> ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Δ.mul_sum, Finset.sum_ite_eq' _ j, if_pos (Finset.mem_erase.mpr ⟨hj, mem_univ _⟩)]

theorem push_vertex (z : Ev r) : ⟪Δ.push t l z, Δ.v l⟫ = Δ.lift t l z := by
  rw [push, sum_inner, ← Δ.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [real_inner_smul_left, Δ.dir_vertex (Finset.ne_of_mem_erase hi), mul_one]

theorem near_dir (z : Ev r) {j : Fin (r + 1)} (hj : j ≠ l) : ⟪Δ.near t l z, Δ.dir l j⟫ = t + (Δ.mul t l z j - Δ.wall t l z j) := by
  rw [near, inner_add_left, Δ.push_dir z hj, wall, gap]; ring

theorem near_mem (z : Ev r) : Δ.near t l z ∈ Δ.cone l t := fun j hj => by
  rw [Δ.near_dir z hj]; linarith [le_max_left (Δ.wall t l z j) 0, show Δ.mul t l z j = max (Δ.wall t l z j) 0 from rfl]

theorem near_active {z : Ev r} {j : Fin (r + 1)} (hj : j ≠ l) (h : 0 ≤ Δ.wall t l z j) : ⟪Δ.near t l z, Δ.dir l j⟫ = t := by
  rw [Δ.near_dir z hj, mul, max_eq_left h]; ring

/-- A displacement whose active comparisons are tight at a feasible point is an inward normal there. -/
theorem push_pair {z w y : Ev r} (hy : y ∈ Δ.cone l t) (h : ∀ j, j ≠ l → 0 < Δ.wall t l w j → 0 ≤ Δ.wall t l z j) :
    0 ≤ ⟪Δ.push t l w, y - Δ.near t l z⟫ := by
  rw [push, sum_inner]
  refine Finset.sum_nonneg fun j hj => ?_
  have hj' := Finset.ne_of_mem_erase hj
  rw [real_inner_smul_left]
  rcases le_or_gt (Δ.wall t l w j) 0 with h0 | h0
  · rw [mul, max_eq_right h0, zero_mul]
  · refine _root_.mul_nonneg (Δ.mul_nonneg w j) ?_
    rw [real_inner_comm, inner_sub_left, Δ.near_active hj' (h j hj' h0)]
    linarith [hy j hj']

/-- The nearest point map as a projection in the sense of `Normal.lean`. -/
def nearest (t : ℝ) (l : Fin (r + 1)) : Projection (Ev r) where
  feasible := Δ.cone l t
  P := Δ.near t l
  mem := Δ.near_mem
  normal z y hy := by
    have := Δ.push_pair (z := z) (w := z) hy fun _ _ h => h.le
    rwa [near, add_sub_cancel_left]

theorem nearest_R (z : Ev r) : (Δ.nearest t l).R z = Δ.push t l z := by
  show Δ.near t l z - z = _; rw [near, add_sub_cancel_left]

theorem push_lip (z w : Ev r) : ‖Δ.push t l z - Δ.push t l w‖ ≤ ‖z - w‖ := by
  simpa only [nearest_R] using (Δ.nearest t l).lipR z w

theorem near_lip (z w : Ev r) : ‖Δ.near t l z - Δ.near t l w‖ ≤ ‖z - w‖ := (Δ.nearest t l).lipP z w

theorem push_cont : Continuous (Δ.push t l) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun z w => by simpa [dist_eq_norm] using Δ.push_lip z w).continuous

theorem near_cont : Continuous (Δ.near t l) := continuous_id.add Δ.push_cont

/-- The nearest point is nearest. -/
theorem push_least {y : Ev r} (hy : y ∈ Δ.cone l t) (z : Ev r) : ‖Δ.push t l z‖ ^ 2 + ‖y - Δ.near t l z‖ ^ 2 ≤ ‖y - z‖ ^ 2 := by
  have h := Δ.push_pair (z := z) (w := z) hy fun _ _ h => h.le
  have e : y - z = Δ.push t l z + (y - Δ.near t l z) := by rw [near]; abel
  rw [e, norm_add_sq_real]; linarith

theorem lift_lip (z w : Ev r) : |Δ.lift t l z - Δ.lift t l w| ≤ ‖z - w‖ := by
  rw [← Δ.push_vertex, ← Δ.push_vertex, ← inner_sub_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc _ ≤ ‖z - w‖ * 1 := mul_le_mul (Δ.push_lip z w) (Δ.vertex_le l) (norm_nonneg _) (norm_nonneg _)
    _ = _ := mul_one _

theorem wall_lip (z w : Ev r) {j : Fin (r + 1)} (hj : j ≠ l) : |Δ.wall t l z j - Δ.wall t l w j| ≤ 3 * ‖z - w‖ := by
  have h1 : Δ.wall t l z j - Δ.wall t l w j = -⟪z - w, Δ.dir l j⟫ - (Δ.lift t l z - Δ.lift t l w) := by
    simp only [wall, gap, inner_sub_left]; ring
  have h2 : |⟪z - w, Δ.dir l j⟫| ≤ ‖z - w‖ * 2 := by
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [Δ.dir_norm hj]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h3 := Δ.lift_lip (t := t) (l := l) z w
  rw [h1]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]; linarith

/-- A wall value grows at least at unit speed in the direction that worsens its comparison. -/
theorem wall_grow (z : Ev r) {j : Fin (r + 1)} (hj : j ≠ l) {s : ℝ} (hs : 0 ≤ s) :
    Δ.wall t l z j + s ≤ Δ.wall t l (z - s • Δ.dir l j) j := by
  have hg (i) (hi : i ≠ l) : Δ.gap t l (z - s • Δ.dir l j) i = Δ.gap t l z i + s + if i = j then s else 0 := by
    rw [gap, gap, inner_sub_left, real_inner_smul_left, Δ.dir_inner hj hi]
    rcases eq_or_ne i j with rfl | h
    · simp; ring
    · simp [h, h.symm]; ring
  have h1 : Δ.lift t l (z - s • Δ.dir l j) ≤ Δ.lift t l z + s := by
    refine Δ.lift_le ?_
    have h2 : Δ.bal t l (z - s • Δ.dir l j) (Δ.lift t l z + s) ≤ ∑ i ∈ univ.erase l, (Δ.mul t l z i + if i = j then s else 0) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hg i (Finset.ne_of_mem_erase hi)]
      have := le_max_left (Δ.wall t l z i) 0
      have h0 := Δ.mul_nonneg (t := t) (l := l) z i
      simp only [mul, wall] at this h0 ⊢
      refine max_le ?_ (by split_ifs <;> linarith)
      split_ifs <;> linarith
    rw [Finset.sum_add_distrib, Δ.mul_sum, Finset.sum_ite_eq' _ j, if_pos (Finset.mem_erase.mpr ⟨hj, mem_univ _⟩)] at h2
    exact h2
  rw [wall, wall, hg j hj, if_pos rfl]; linarith

/-- The two points have the same active comparisons, up to ties. -/
def Same (t : ℝ) (l : Fin (r + 1)) (z w : Ev r) : Prop :=
  ∀ j, j ≠ l → (0 ≤ Δ.wall t l z j ∧ 0 ≤ Δ.wall t l w j) ∨ (Δ.wall t l z j ≤ 0 ∧ Δ.wall t l w j ≤ 0)

/-- Between points with the same active comparisons the walls and multipliers are affine. -/
theorem lift_segment {z w : Ev r} (h : Δ.Same t l z w) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Δ.lift t l ((1 - q) • z + q • w) = (1 - q) * Δ.lift t l z + q * Δ.lift t l w := by
  refine Δ.lift_unique ?_
  have e : (1 - q) * Δ.lift t l z + q * Δ.lift t l w = ∑ j ∈ univ.erase l, ((1 - q) * Δ.mul t l z j + q * Δ.mul t l w j) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Δ.mul_sum, Δ.mul_sum]
  conv_rhs => rw [e]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h2 : Δ.gap t l ((1 - q) • z + q • w) j - ((1 - q) * Δ.lift t l z + q * Δ.lift t l w) =
      (1 - q) * Δ.wall t l z j + q * Δ.wall t l w j := by
    simp only [wall, gap, inner_add_left, real_inner_smul_left]; ring
  rw [h2, mul, mul]
  rcases h j (Finset.ne_of_mem_erase hj) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [max_eq_left a, max_eq_left b, max_eq_left]
    exact add_nonneg (_root_.mul_nonneg (by linarith) a) (_root_.mul_nonneg h0 b)
  · rw [max_eq_right a, max_eq_right b, max_eq_right]
    · ring
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) a) (mul_nonpos_of_nonneg_of_nonpos h0 b)

theorem wall_segment {z w : Ev r} (h : Δ.Same t l z w) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (j : Fin (r + 1)) :
    Δ.wall t l ((1 - q) • z + q • w) j = (1 - q) * Δ.wall t l z j + q * Δ.wall t l w j := by
  rw [wall, Δ.lift_segment h h0 h1]
  simp only [wall, gap, inner_add_left, real_inner_smul_left]; ring

theorem push_segment {z w : Ev r} (h : Δ.Same t l z w) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Δ.push t l ((1 - q) • z + q • w) = (1 - q) • Δ.push t l z + q • Δ.push t l w := by
  rw [push, push, push, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_smul, smul_smul, ← add_smul, mul, Δ.wall_segment h h0 h1, mul, mul]
  congr 1
  rcases h j (Finset.ne_of_mem_erase hj) with ⟨a, b⟩ | ⟨a, b⟩
  · rw [max_eq_left a, max_eq_left b, max_eq_left]
    exact add_nonneg (_root_.mul_nonneg (by linarith) a) (_root_.mul_nonneg h0 b)
  · rw [max_eq_right a, max_eq_right b, max_eq_right]
    · ring
    · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) a) (mul_nonpos_of_nonneg_of_nonpos h0 b)

/-- A change of the active comparisons forces a wall value to be small. -/
theorem crossing {z w : Ev r} (h : ¬ Δ.Same t l z w) : ∃ j, j ≠ l ∧ |Δ.wall t l z j| ≤ 3 * ‖z - w‖ := by
  simp only [Same, not_forall] at h
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, hj, le_trans ?_ (Δ.wall_lip (t := t) z w hj)⟩
  push Not at h
  rcases le_total 0 (Δ.wall t l z j) with h0 | h0
  · have := h.1 h0
    rw [abs_of_nonneg h0, abs_of_nonneg (by linarith)]; linarith
  · rcases h0.eq_or_lt with h2 | h2
    · rw [h2, abs_zero]; exact abs_nonneg _
    · have := h.2 h0
      rw [abs_of_neg h2, abs_of_neg (by linarith)]; linarith

/-- On one cell the displacement changes orthogonally to the nearest point. -/
theorem cell_orth {z w : Ev r} (h : Δ.Same t l z w) : ⟪Δ.push t l z - Δ.push t l w, Δ.near t l z - Δ.near t l w⟫ = 0 := by
  have a : 0 ≤ ⟪Δ.push t l z, Δ.near t l z - Δ.near t l w⟫ :=
    Δ.push_pair (Δ.near_mem z) fun j hj h0 => by rcases h j hj with h | h <;> linarith
  have b : 0 ≤ ⟪Δ.push t l w, Δ.near t l w - Δ.near t l z⟫ :=
    Δ.push_pair (Δ.near_mem w) fun j hj h0 => by rcases h j hj with h | h <;> linarith
  have c : 0 ≤ ⟪Δ.push t l z, Δ.near t l w - Δ.near t l z⟫ :=
    Δ.push_pair (Δ.near_mem w) fun j hj h0 => h0.le
  have d : 0 ≤ ⟪Δ.push t l w, Δ.near t l z - Δ.near t l w⟫ :=
    Δ.push_pair (Δ.near_mem z) fun j hj h0 => h0.le
  rw [← neg_sub, inner_neg_right] at b c
  rw [inner_sub_left]; linarith

/-- The displacement scales with the margin. -/
theorem push_scale {c : ℝ} (hc : 0 < c) (z : Ev r) : Δ.push (c * t) l (c • z) = c • Δ.push t l z := by
  have hg (j) : Δ.gap (c * t) l (c • z) j = c * Δ.gap t l z j := by rw [gap, gap, real_inner_smul_left]; ring
  have hl : Δ.lift (c * t) l (c • z) = c * Δ.lift t l z := by
    refine Δ.lift_unique ?_
    conv_rhs => rw [← Δ.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hg, ← mul_sub, ← mul_zero c, ← mul_max_of_nonneg _ _ hc.le]; rfl
  rw [push, push, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, mul, mul, wall, hg, hl, ← mul_sub, mul_max_of_nonneg _ _ hc.le, mul_zero]; rfl

/-- The displacement is orthogonal to the nearest point measured from the apex. -/
theorem push_apex (z : Ev r) : ⟪Δ.push t l z, Δ.near t l z - t • Δ.v l⟫ = 0 := by
  rw [push, sum_inner]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj' := Finset.ne_of_mem_erase hj
  rw [real_inner_smul_left]
  rcases le_total (Δ.wall t l z j) 0 with h | h
  · rw [mul, max_eq_right h, zero_mul]
  · rw [real_inner_comm, inner_sub_left, Δ.near_active hj' h, real_inner_smul_left, real_inner_comm, Δ.dir_vertex hj']; ring

theorem push_norm (z : Ev r) : ‖Δ.push t l z‖ ^ 2 = t * Δ.lift t l z - ⟪Δ.push t l z, z⟫ := by
  have h := Δ.push_apex (t := t) (l := l) z
  rw [near, inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_smul_right, Δ.push_vertex] at h
  linarith

theorem apex_mem (l : Fin (r + 1)) (t : ℝ) : t • Δ.v l ∈ Δ.cone l t := fun j hj => by
  rw [real_inner_smul_left, real_inner_comm, Δ.dir_vertex hj, mul_one]

theorem cone_mono {s : ℝ} (h : s ≤ t) : Δ.cone l t ⊆ Δ.cone l s := fun _ hy j hj => h.trans (hy j hj)

theorem cone_blend {s q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {x y : Ev r} (hx : x ∈ Δ.cone l s) (hy : y ∈ Δ.cone l t) :
    (1 - q) • x + q • y ∈ Δ.cone l ((1 - q) * s + q * t) := fun j hj => by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx j hj) (by linarith)) (mul_le_mul_of_nonneg_left (hy j hj) h0)

theorem cone_shift {b : ℝ} {y : Ev r} (hy : y ∈ Δ.cone l t) : y + b • Δ.v l ∈ Δ.cone l (t + b) := fun j hj => by
  rw [inner_add_left, real_inner_smul_left, real_inner_comm, real_inner_comm _ (Δ.v l), Δ.dir_vertex hj, mul_one, real_inner_comm]
  linarith [hy j hj]

theorem cone_closed (l : Fin (r + 1)) (t : ℝ) : IsClosed (Δ.cone l t) := by
  have : Δ.cone l t = ⋂ j, ⋂ (_ : j ≠ l), {y | t ≤ ⟪y, Δ.dir l j⟫} := by ext; simp [cone]
  rw [this]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

/-- At a negative margin a ball around zero is feasible. -/
theorem ball_mem {y : Ev r} (h : Real.sqrt 2 * ‖y‖ ≤ -t) : y ∈ Δ.cone l t := fun j hj => by
  have := (abs_le.mp (abs_real_inner_le_norm y (Δ.dir l j))).1
  rw [Δ.dir_norm hj] at this; linarith
end Simplex
end Multi
#print axioms Multi.Simplex.push_least
#print axioms Multi.Simplex.cell_orth
#print axioms Multi.Simplex.wall_grow
#print axioms Multi.Simplex.push_segment
#print axioms Multi.Simplex.crossing
