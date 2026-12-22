import Pursuit.Duplicate
import Mathlib.Algebra.Ring.GeomSum
/-! Positivity and ultrametricity of an exchangeable positive semidefinite array with the
insertion rule. Both follow by duplicating replicas until positivity fails. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Clock.Twin
variable {P : Measure Table} {ν : Measure ℝ} {c : ℝ} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A new replica of the same kind as the replica `p` gives the next configuration. -/
theorem Replicas.extend (h : Replicas P ν c) {J : ℕ → ℕ → Set ℝ} (hs : ∀ i j, J i j = J j i) {n p : ℕ}
    {x : ℝ} (hc : ∀ i < n, i ≠ p → J i n = J i p) (hx : J p n = Iio x)
    (hpos : P (conf J n ∩ near J n p n ∩ {y | y p n < x}) ≠ 0) : P (conf J (n + 1)) ≠ 0 := by
  refine fun h0 => hpos (measure_mono_null_ae ?_ h0)
  filter_upwards [h.symm] with y hy hz
  have new (i : ℕ) (hi : i < n) : y i n ∈ J i n := by
    by_cases hip : i = p
    · rw [hip, hx]; exact hz.2
    · rw [hc i hi hip]; exact hz.1.2 i hi hip
  intro i hi j hj hij
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl <;> rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact hz.1.1 i hi j hj hij
  · exact new i hi
  · rw [hy, hs]; exact new j hj
  · exact absurd rfl hij

/-- **Positivity.** -/
theorem Replicas.nonneg (h : Replicas P ν c) : ∀ᵐ y ∂P, 0 ≤ y 0 1 := by
  have key (ε : ℝ) (hε : 0 < ε) : ∀ᵐ y ∂P, -ε ≤ y 0 1 := by
    rw [ae_iff]
    by_contra h0
    set J : ℕ → ℕ → Set ℝ := fun _ _ => Iio (-ε) with hJ
    have all (n : ℕ) : P (conf J (n + 2)) ≠ 0 := by
      induction n with
      | zero =>
        refine fun h1 => h0 (measure_mono_null_ae ?_ h1)
        filter_upwards [h.symm] with y hy hz
        have hz' : y 0 1 < -ε := not_le.mp hz
        intro i hi j hj hij
        have : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
        rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hz'
        · rw [hy]; exact hz'
      | succ n ih =>
        exact h.extend (J := J) (fun _ _ => rfl) (p := 0) (fun _ _ _ => rfl) rfl
          (h.duplicate (J := J) (fun _ _ => measurableSet_Iio) (fun _ _ => rfl) (by omega) (by omega)
            (fun _ _ _ => Subset.rfl) ih)
    obtain ⟨N, hN⟩ := exists_nat_gt (c / ε)
    refine all N (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [h.gram, h.diag] with y hg hd hy
    have h1 := hg (N + 2) fun _ => 1
    have h2 (i : ℕ) (hi : i ∈ Finset.range (N + 2)) :
        ∑ j ∈ Finset.range (N + 2), (1:ℝ) * 1 * y i j ≤ c - (N + 1) * ε := by
      rw [← Finset.add_sum_erase _ _ hi, hd]
      have h3 : ∑ j ∈ (Finset.range (N + 2)).erase i, (1:ℝ) * 1 * y i j ≤ ∑ _j ∈ (Finset.range (N + 2)).erase i, -ε := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [one_mul, one_mul]
        exact (hy i (Finset.mem_range.mp hi) j (Finset.mem_range.mp (Finset.mem_of_mem_erase hj)) (Finset.ne_of_mem_erase hj).symm).le
      rw [Finset.sum_const, Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul] at h3
      have h4 : ((N + 2 - 1 : ℕ) : ℝ) = N + 1 := by rw [show N + 2 - 1 = N + 1 by omega]; push_cast; ring
      rw [h4] at h3
      linarith
    have h5 := h1.trans (Finset.sum_le_sum h2)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h5
    have h6 : c < N * ε := (div_lt_iff₀ hε).mp hN
    have h7 : (0:ℝ) < ((N + 2 : ℕ) : ℝ) := by positivity
    have h8 := nonneg_of_mul_nonneg_right h5 h7
    nlinarith
  have h1 : ∀ᵐ y ∂P, ∀ k : ℕ, -(1 / ((k:ℝ) + 1)) ≤ y 0 1 := ae_all_iff.mpr fun k => key _ (by positivity)
  filter_upwards [h1] with y hy
  have h2 : Tendsto (fun k : ℕ => -(1 / ((k:ℝ) + 1))) atTop (𝓝 (-0)) := tendsto_one_div_add_atTop_nhds_zero_nat.neg
  rw [neg_zero] at h2
  exact le_of_tendsto' h2 hy

/-- The sign of a replica in the final comparison. -/
def side (j : ℕ) : ℝ := (-1) ^ j

theorem side_sum (m : ℕ) : ∑ j ∈ Finset.range (2 * m), side j = 0 := by
  unfold side; rw [neg_one_geom_sum, if_pos (even_two_mul m)]

/-- A triple with two different small overlaps, after the second and third replicas are
repeated `m` times. -/
theorem crossed {y : Table} {D a b r δ : ℝ} {m : ℕ} (hm : 0 < m) (hδ : 0 ≤ δ) (hs : ∀ i j, y i j = y j i) (hd : ∀ i, y i i = D)
    (hg : ∀ (n : ℕ) (x : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j)
    (h1 : ∀ j < 2 * m, side j * y 0 (j + 1) ≤ side j * ((a + b) / 2) - (b - a) / 2 + δ)
    (h2 : ∀ i < 2 * m, ∀ j < 2 * m, i ≠ j → side i * side j * y (i + 1) (j + 1) ≤ side i * side j * r + δ) {s : ℝ} (hs0 : 0 ≤ s) :
    0 ≤ s ^ 2 * D - s * (b - a) + 2 * s * δ + δ + (|D| + |r|) / (2 * m) := by
  have hm' : (0:ℝ) < 2 * m := by positivity
  set t : ℝ := 1 / (2 * m) with ht
  have ht0 : 0 < t := by positivity
  have htm : t * (2 * m) = 1 := by rw [ht]; field_simp
  have sq (j : ℕ) : side j * side j = 1 := by unfold side; rw [← mul_pow]; simp
  have h := hg (2 * m + 1) fun i => match i with
    | 0 => s
    | j + 1 => t * side j
  simp only [Finset.sum_range_succ'] at h
  have e1 : ∑ i ∈ Finset.range (2 * m), t * side i * s * y (i + 1) 0 ≤ s * t * (2 * m * (-((b - a) / 2) + δ)) := by
    have h3 : ∑ i ∈ Finset.range (2 * m), t * side i * s * y (i + 1) 0 ≤
        ∑ i ∈ Finset.range (2 * m), s * t * (side i * ((a + b) / 2) + (-((b - a) / 2) + δ)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [hs]
      have := mul_le_mul_of_nonneg_left (h1 i (Finset.mem_range.mp hi)) (mul_nonneg hs0 ht0.le)
      linarith
    refine h3.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, side_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  have e2 : ∑ j ∈ Finset.range (2 * m), s * (t * side j) * y 0 (j + 1) ≤ s * t * (2 * m * (-((b - a) / 2) + δ)) := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) e1
    rw [hs 0]; ring
  have e3 : ∑ i ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (2 * m), t * side i * (t * side j) * y (i + 1) (j + 1) ≤
      t ^ 2 * ((2 * m) ^ 2 * δ + 2 * m * (|D| + |r|)) := by
    have h3 : ∑ i ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (2 * m), t * side i * (t * side j) * y (i + 1) (j + 1) ≤
        ∑ i ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (2 * m),
          t ^ 2 * (side i * side j * r + δ + if i = j then |D| + |r| else 0) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have e : t * side i * (t * side j) * y (i + 1) (j + 1) = t ^ 2 * (side i * side j * y (i + 1) (j + 1)) := by ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
      by_cases hij : i = j
      · rw [if_pos hij, hij, sq, hd, one_mul, one_mul]
        linarith [le_abs_self D, neg_abs_le r]
      · rw [if_neg hij, add_zero]
        exact h2 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hij
    refine h3.trans (le_of_eq ?_)
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq]
    have h4 : ∑ i ∈ Finset.range (2 * m), ∑ j ∈ Finset.range (2 * m), side i * side j * r = 0 := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum, side_sum, mul_zero]; simp
    rw [h4]
    have h5 : ∑ x ∈ Finset.range (2 * m), (if x ∈ Finset.range (2 * m) then |D| + |r| else 0) = 2 * m * (|D| + |r|) := by
      rw [Finset.sum_congr rfl fun x hx => if_pos hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    rw [h5]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  rw [Finset.sum_add_distrib, hd 0] at h
  have e4 : t ^ 2 * ((2 * m) ^ 2 * δ + 2 * m * (|D| + |r|)) = δ + (|D| + |r|) / (2 * m) := by
    have : (|D| + |r|) / (2 * m) = t * (|D| + |r|) := by rw [ht]; ring
    rw [this]
    linear_combination (δ * (t * (2 * m) + 1) + t * (|D| + |r|)) * htm
  have e5 : s * t * (2 * m * (-((b - a) / 2) + δ)) = s * (-((b - a) / 2) + δ) := by
    linear_combination (s * (-((b - a) / 2) + δ)) * htm
  rw [e4] at e3; rw [e5] at e1 e2
  nlinarith
/-- Three kinds of replicas: the first one, copies of the second and copies of the third. -/
def kind : ℕ → ℕ
  | 0 => 0
  | j + 1 => if Even j then 1 else 2

/-- Allowed overlaps between two kinds. -/
def box (a b r δ : ℝ) (u v : ℕ) : Set ℝ :=
  if u = v then Iio (r + δ) else if u = 0 ∨ v = 0 then (if u = 1 ∨ v = 1 then Ioo (a - δ) (a + δ) else Ioo (b - δ) (b + δ))
    else Ioo (r - δ) (r + δ)

theorem box_symm (a b r δ : ℝ) (u v : ℕ) : box a b r δ u v = box a b r δ v u := by
  simp only [box, eq_comm (a := u) (b := v), or_comm (a := u = 0), or_comm (a := u = 1)]

theorem box_meas (a b r δ : ℝ) (u v : ℕ) : MeasurableSet (box a b r δ u v) := by
  unfold box; split_ifs <;> measurability

theorem box_le {a b r δ : ℝ} (hab : a < b) (hbr : b ≤ r) (u v : ℕ) : box a b r δ u v ⊆ Iio (r + δ) := by
  unfold box
  split_ifs
  · exact Subset.rfl
  · exact fun x hx => hx.2.trans_le (by linarith)
  · exact fun x hx => hx.2.trans_le (by linarith)
  · exact fun x hx => hx.2

theorem Replicas.no_triple (h : Replicas P ν c) {a b r : ℝ} (hab : a < b) (hbr : b ≤ r)
    (hpos : ∀ δ : ℝ, 0 < δ → P {y | y 0 1 ∈ Ioo (a - δ) (a + δ) ∧ y 0 2 ∈ Ioo (b - δ) (b + δ) ∧ y 1 2 ∈ Ioo (r - δ) (r + δ)} ≠ 0) :
    False := by
  have all (δ : ℝ) (hδ : 0 < δ) (j : ℕ) : P (conf (fun i k => box a b r δ (kind i) (kind k)) (j + 3)) ≠ 0 := by
    set J : ℕ → ℕ → Set ℝ := fun i k => box a b r δ (kind i) (kind k) with hJ
    have hs (i k : ℕ) : J i k = J k i := box_symm _ _ _ _ _ _
    induction j with
    | zero =>
      refine fun h1 => hpos δ hδ (measure_mono_null_ae ?_ h1)
      filter_upwards [h.symm] with y hy ⟨h01, h02, h12⟩
      have e01 : J 0 1 = Ioo (a - δ) (a + δ) := by simp [hJ, box, kind]
      have e02 : J 0 2 = Ioo (b - δ) (b + δ) := by simp [hJ, box, kind]
      have e12 : J 1 2 = Ioo (r - δ) (r + δ) := by simp [hJ, box, kind]
      intro i hi k hk hik
      have : i = 0 ∧ k = 1 ∨ i = 1 ∧ k = 0 ∨ i = 0 ∧ k = 2 ∨ i = 2 ∧ k = 0 ∨ i = 1 ∧ k = 2 ∨ i = 2 ∧ k = 1 := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [e01]; exact h01
      · rw [hs, e01, hy]; exact h01
      · rw [e02]; exact h02
      · rw [hs, e02, hy]; exact h02
      · rw [e12]; exact h12
      · rw [hs, e12, hy]; exact h12
    | succ j ih =>
      have hk : kind (j + 3) = kind (j + 1) := by
        have : Even (j + 2) ↔ Even j := by simp [Nat.even_add]
        simp only [kind, this]
      exact h.extend (J := J) hs (p := j + 1) (fun i _ _ => by simp only [hJ, hk]) (by simp only [hJ, hk, box, if_true])
        (h.duplicate (fun _ _ => box_meas _ _ _ _ _ _) hs (by omega) (by omega) (fun i _ _ => box_le hab hbr _ _) ih)
  set s : ℝ := (b - a) / (2 * (|c| + 1)) with hsd
  have hs0 : 0 < s := div_pos (by linarith) (by positivity)
  have ineq (δ : ℝ) (hδ : 0 < δ) (m : ℕ) : 0 ≤ s ^ 2 * c - s * (b - a) + 2 * s * δ + δ + (|c| + |r|) / (2 * (m + 1 : ℕ)) := by
    have h1 := all δ hδ (2 * m)
    have h2 := nonempty_of_measure_ne_zero (μ := P) (s := conf (fun i k => box a b r δ (kind i) (kind k)) (2 * m + 3) ∩
      {y | (∀ i j, y i j = y j i) ∧ (∀ i, y i i = c) ∧
        ∀ (n : ℕ) (x : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j}) (by
      rw [measure_inter_conull]
      · exact h1
      · refine measure_eq_zero_iff_ae_notMem.mpr ?_
        filter_upwards [h.symm, h.diag, h.gram] with y h1 h2 h3 h4
        exact h4 ⟨h1, h2, h3⟩)
    obtain ⟨y, hy, ys, yd, yg⟩ := h2
    have ev (j : ℕ) (h : Even j) : side j = 1 ∧ kind (j + 1) = 1 := ⟨h.neg_one_pow, by simp [kind, h]⟩
    have od (j : ℕ) (h : ¬Even j) : side j = -1 ∧ kind (j + 1) = 2 :=
      ⟨(Nat.not_even_iff_odd.mp h).neg_one_pow, by simp [kind, h]⟩
    refine crossed (m := m + 1) (by omega) hδ.le ys yd yg (fun j hj => ?_) (fun i hi j hj hij => ?_) hs0.le
    · have h3 := hy 0 (by omega) (j + 1) (by omega) (by omega)
      by_cases e : Even j
      · simp only [(ev j e).2, show kind 0 = 0 from rfl, box] at h3
        rw [(ev j e).1]
        have := (show y 0 (j + 1) ∈ Ioo (a - δ) (a + δ) by simpa using h3).2
        linarith
      · simp only [(od j e).2, show kind 0 = 0 from rfl, box] at h3
        rw [(od j e).1]
        have := (show y 0 (j + 1) ∈ Ioo (b - δ) (b + δ) by simpa using h3).1
        linarith
    · have h3 := hy (i + 1) (by omega) (j + 1) (by omega) (by omega)
      by_cases e : Even i <;> by_cases e' : Even j
      · simp only [(ev i e).2, (ev j e').2, box, if_true] at h3
        rw [(ev i e).1, (ev j e').1]
        have := mem_Iio.mp h3; linarith
      · simp only [(ev i e).2, (od j e').2, box] at h3
        rw [(ev i e).1, (od j e').1]
        have := (show y (i + 1) (j + 1) ∈ Ioo (r - δ) (r + δ) by simpa using h3).1
        linarith
      · simp only [(od i e).2, (ev j e').2, box] at h3
        rw [(od i e).1, (ev j e').1]
        have := (show y (i + 1) (j + 1) ∈ Ioo (r - δ) (r + δ) by simpa using h3).1
        linarith
      · simp only [(od i e).2, (od j e').2, box, if_true] at h3
        rw [(od i e).1, (od j e').1]
        have := mem_Iio.mp h3; linarith
  have lim (δ : ℝ) (hδ : 0 < δ) : 0 ≤ s ^ 2 * c - s * (b - a) + 2 * s * δ + δ := by
    have h1 : Tendsto (fun m : ℕ => s ^ 2 * c - s * (b - a) + 2 * s * δ + δ + (|c| + |r|) / 2 * (1 / ((m:ℝ) + 1))) atTop
        (𝓝 (s ^ 2 * c - s * (b - a) + 2 * s * δ + δ + (|c| + |r|) / 2 * 0)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _).const_add _
    rw [mul_zero, add_zero] at h1
    refine ge_of_tendsto' h1 fun m => (ineq δ hδ m).trans (le_of_eq ?_)
    push_cast; field_simp
  have h1 : s * (2 * (|c| + 1)) = b - a := by rw [hsd]; field_simp
  have h2 : s ^ 2 * c ≤ s * (b - a) / 2 := by
    rw [← h1]
    nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (le_abs_self c)), sq_nonneg s]
  have h3 : 0 < s * (b - a) := mul_pos hs0 (by linarith)
  have h4 := lim (s * (b - a) / (4 * (2 * s + 1))) (by positivity)
  have h5 : s * (b - a) / (4 * (2 * s + 1)) * (2 * s + 1) = s * (b - a) / 4 := by field_simp
  nlinarith

/-- Among the overlaps of three replicas the smallest is attained twice. -/
theorem Replicas.ultra (h : Replicas P ν c) : ∀ᵐ y ∂P, min (y 0 2) (y 1 2) ≤ y 0 1 := by
  rw [ae_iff]
  by_contra h0
  set T : Table → ℝ × ℝ × ℝ := fun y => (y 0 1, y 0 2, y 1 2) with hT
  have Tm : Measurable T := (entry_meas 0 1).prodMk ((entry_meas 0 2).prodMk (entry_meas 1 2))
  set S : Set (ℝ × ℝ × ℝ) := {x | x.1 < min x.2.1 x.2.2} with hS
  have Sm : MeasurableSet S := measurableSet_lt measurable_fst (measurable_snd.fst.min measurable_snd.snd)
  have h1 : (P.map T) S ≠ 0 := by
    rw [Measure.map_apply Tm Sm]
    convert! h0 using 2
    ext y; simp [hT, hS]
  obtain ⟨⟨a, b, r⟩, hx, hp⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure h1
  have hab : a < b := hx.trans_le (min_le_left _ _)
  have har : a < r := hx.trans_le (min_le_right _ _)
  have pos (δ : ℝ) (hδ : 0 < δ) :
      P {y | y 0 1 ∈ Ioo (a - δ) (a + δ) ∧ y 0 2 ∈ Ioo (b - δ) (b + δ) ∧ y 1 2 ∈ Ioo (r - δ) (r + δ)} ≠ 0 := by
    have hU : Ioo (a - δ) (a + δ) ×ˢ Ioo (b - δ) (b + δ) ×ˢ Ioo (r - δ) (r + δ) ∈ 𝓝[S] (a, b, r) := by
      refine mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (Ioo_mem_nhds ?_ ?_) (prod_mem_nhds (Ioo_mem_nhds ?_ ?_) (Ioo_mem_nhds ?_ ?_))) <;> linarith
    have := hp _ hU
    rw [Measure.map_apply Tm (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))] at this
    exact this.ne'
  rcases le_total b r with hbr | hrb
  · exact h.no_triple hab hbr pos
  · refine h.no_triple har hrb fun δ hδ h2 => pos δ hδ ?_
    have hm : MeasurableSet {y : Table | y 0 1 ∈ Ioo (a - δ) (a + δ) ∧ y 0 2 ∈ Ioo (r - δ) (r + δ) ∧ y 1 2 ∈ Ioo (b - δ) (b + δ)} :=
      (entry_meas 0 1 measurableSet_Ioo).inter ((entry_meas 0 2 measurableSet_Ioo).inter (entry_meas 1 2 measurableSet_Ioo))
    rw [← (h.perm (Equiv.swap 0 1)).measure_preimage hm.nullMeasurableSet] at h2
    refine measure_mono_null_ae ?_ h2
    filter_upwards [h.symm] with y hy ⟨g1, g2, g3⟩
    have e2 : Equiv.swap 0 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    change y (Equiv.swap 0 1 0) (Equiv.swap 0 1 1) ∈ _ ∧ y (Equiv.swap 0 1 0) (Equiv.swap 0 1 2) ∈ _ ∧
      y (Equiv.swap 0 1 1) (Equiv.swap 0 1 2) ∈ _
    rw [e2, Equiv.swap_apply_left, Equiv.swap_apply_right, hy 1 0]
    exact ⟨g1, g3, g2⟩

/-- Some permutation takes the first three replicas to any three distinct ones. -/
theorem triple_perm {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∃ e : Equiv.Perm ℕ, e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  set e1 := Equiv.swap 0 i with h1
  have a0 : e1 0 = i := Equiv.swap_apply_left _ _
  set e2 := Equiv.swap 1 (e1.symm j) with h2
  have j0 : e1.symm j ≠ 0 := fun h => hij (by rw [← a0, ← h, Equiv.apply_symm_apply])
  have b0 : e2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) j0.symm
  have b1 : e2 1 = e1.symm j := Equiv.swap_apply_left _ _
  set k' := e2.symm (e1.symm k) with hk'
  have ek : e1 (e2 k') = k := by rw [hk', Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have k0 : k' ≠ 0 := fun h => hik (by rw [← ek, h, b0, a0])
  have k1 : k' ≠ 1 := fun h => hjk (by rw [← ek, h, b1, Equiv.apply_symm_apply])
  refine ⟨(Equiv.swap 2 k').trans (e2.trans e1), ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) k0.symm, b0, a0]
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) k1.symm, b1, Equiv.apply_symm_apply]
  · simp only [Equiv.trans_apply]
    rw [Equiv.swap_apply_left, ek]

/-- **Ultrametricity.** The array has all the properties used for the cascades. -/
theorem Replicas.similarity (h : Replicas P ν c) : ∀ᵐ y ∂P, Similarity y c := by
  have h1 : ∀ᵐ y ∂P, ∀ i j k : ℕ, i ≠ j → i ≠ k → j ≠ k → min (y i k) (y j k) ≤ y i j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun k => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => absurd hij h
    by_cases hik : i = k
    · exact Eventually.of_forall fun _ _ h => absurd hik h
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ _ _ h => absurd hjk h
    obtain ⟨e, rfl, rfl, rfl⟩ := triple_perm hij hik hjk
    filter_upwards [(h.perm e).quasiMeasurePreserving.ae h.ultra] with y hy _ _ _ using hy
  filter_upwards [h1, h.symm, h.diag, h.gram] with y hu hs hd hg
  have cap (i j : ℕ) : y i j ≤ c := by
    by_cases hij : i = j
    · rw [hij, hd]
    set n := max i j + 1 with hn
    have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hj : j ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have h2 := hg n fun k => (if k = i then 1 else 0) - if k = j then 1 else 0
    have e : ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, ((if k = i then (1:ℝ) else 0) - if k = j then 1 else 0) *
        ((if l = i then 1 else 0) - if l = j then 1 else 0) * y k l = y i i - y i j - (y j i - y j j) := by
      simp only [mul_sub, sub_mul, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_sub_distrib,
        Finset.sum_ite_eq', hi, hj, if_true]
      ring
    rw [e, hd, hd, hs j i] at h2
    linarith
  refine ⟨hd, hs, fun i j k => ?_⟩
  by_cases hij : i = j
  · rw [hij]; exact min_le_right _ _
  by_cases hik : i = k
  · rw [hik, hs k j]; exact min_le_left _ _
  by_cases hjk : j = k
  · rw [hjk, hd]; exact (min_le_left _ _).trans (cap _ _)
  have := hu j k i hjk (Ne.symm hij) (Ne.symm hik)
  rwa [hs j i, hs k i] at this

/-- The insertion rule and positivity give the full set of identities. -/
theorem Replicas.gg (h : Replicas P ν c) : GG P id ν c :=
  ⟨fun n => cut_meas n, h.similarity, fun n A hA i E hE => h.insert n A hA i E hE⟩
end Projection.Clock.Twin
#print axioms Projection.Clock.Twin.Replicas.nonneg
#print axioms Projection.Clock.Twin.Replicas.similarity
#print axioms Projection.Clock.Twin.Replicas.gg
