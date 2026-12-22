import Pursuit.ClockGG
import Mathlib.Analysis.PSeries
/-! Duplicating a replica. In an exchangeable array with the insertion rule, every configuration
of positive probability stays possible after one replica is repeated, with an overlap between
the two copies below any level that exceeds the other overlaps of that replica. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Clock.Twin

/-- The law of an infinite array of overlaps: exchangeable, positive semidefinite, with constant
diagonal `c` and the insertion rule. Ultrametricity is not assumed. -/
structure Replicas (P : Measure Table) (ν : Measure ℝ) (c : ℝ) : Prop where
  perm : ∀ e : Equiv.Perm ℕ, MeasurePreserving (fun (y : Table) i j => y (e i) (e j)) P P
  diag : ∀ᵐ y ∂P, ∀ i, y i i = c
  symm : ∀ᵐ y ∂P, ∀ i j, y i j = y j i
  gram : ∀ᵐ y ∂P, ∀ (n : ℕ) (x : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j
  insert : ∀ n (A : Set (Square n)), MeasurableSet A → ∀ (i : Fin n) (E : Set ℝ), MeasurableSet E →
    (n:ℝ≥0∞) * P {y | cut n y ∈ A ∧ y i n ∈ E} = sectionMass (P.map (cut n)) A i E ν

theorem entry_meas (i j : ℕ) : Measurable fun y : Table => y i j := (measurable_pi_apply j).comp (measurable_pi_apply i)

theorem cut_meas (n : ℕ) : Measurable (cut n) := measurable_pi_lambda _ fun z => entry_meas z.1 z.2

/-- Extend a finite panel by zero. -/
def grow (n : ℕ) (z : Square n) : Table := fun i j => if h : i < n ∧ j < n then z (⟨i, h.1⟩, ⟨j, h.2⟩) else 0

theorem grow_meas (n : ℕ) : Measurable (grow n) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases h : i < n ∧ j < n
  · simp only [grow, h, and_self, dif_pos]; exact measurable_pi_apply _
  · simp only [grow, h, dif_neg, not_false_eq_true]; exact measurable_const

/-- An event that depends on the first `n` replicas. -/
def Within (n : ℕ) (F : Set Table) : Prop := ∀ x y : Table, (∀ i < n, ∀ j < n, x i j = y i j) → x ∈ F → y ∈ F

variable {P : Measure Table} {ν : Measure ℝ} {c : ℝ}

theorem Replicas.add (h : Replicas P ν c) {n : ℕ} {F : Set Table} (hF : MeasurableSet F) (hn : Within n F)
    {p : ℕ} (hp : p < n) {E : Set ℝ} (hE : MeasurableSet E) :
    (n:ℝ≥0∞) * P (F ∩ {y | y p n ∈ E}) =
      P F * ν E + ∑ j ∈ Finset.range n, if p = j then 0 else P (F ∩ {y | y p j ∈ E}) := by
  have hA : MeasurableSet (grow n ⁻¹' F) := grow_meas n hF
  have e (y : Table) : cut n y ∈ grow n ⁻¹' F ↔ y ∈ F := by
    have hy : ∀ i < n, ∀ j < n, grow n (cut n y) i j = y i j := fun i hi j hj => by simp [grow, cut, hi, hj]
    exact ⟨hn _ _ hy, hn _ _ fun i hi j hj => (hy i hi j hj).symm⟩
  have h1 := h.insert n _ hA ⟨p, hp⟩ E hE
  have e1 : {y : Table | cut n y ∈ grow n ⁻¹' F ∧ y p n ∈ E} = F ∩ {y | y p n ∈ E} := by
    ext y; exact and_congr_left' (e y)
  have e2 : (P.map (cut n)) (grow n ⁻¹' F) = P F := by
    rw [Measure.map_apply (cut_meas n) hA]; congr 1; ext y; exact e y
  simp only [sectionMass] at h1
  rw [e1, e2] at h1
  rw [h1, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : p = j
  · rw [if_pos (Fin.ext hj), if_pos hj]
  · have hz : Measurable fun z : Square n => z (⟨p, hp⟩, j) := measurable_pi_apply _
    have hB : MeasurableSet (grow n ⁻¹' F ∩ {z | z (⟨p, hp⟩, j) ∈ E}) := hA.inter (hz hE)
    rw [if_neg fun h => hj (congrArg Fin.val h), if_neg hj, Measure.map_apply (cut_meas n) hB]
    congr 1; ext y; exact and_congr_left' (e y)

/-- The overlaps of the first `n` replicas lie in given sets. -/
def conf (J : ℕ → ℕ → Set ℝ) (n : ℕ) : Set Table := {y | ∀ i < n, ∀ j < n, i ≠ j → y i j ∈ J i j}

/-- The same without the replica `p`. -/
def base (J : ℕ → ℕ → Set ℝ) (n p : ℕ) : Set Table := {y | ∀ i < n, ∀ j < n, i ≠ p → j ≠ p → i ≠ j → y i j ∈ J i j}

/-- The replica `m` could replace `p`. -/
def near (J : ℕ → ℕ → Set ℝ) (n p m : ℕ) : Set Table := {y | ∀ i < n, i ≠ p → y i m ∈ J i p}

variable {J : ℕ → ℕ → Set ℝ} {n p : ℕ}

theorem conf_meas (hJ : ∀ i j, MeasurableSet (J i j)) (n : ℕ) : MeasurableSet (conf J n) := by
  simp only [conf, ofPred_forall]
  exact .iInter fun i => .iInter fun _ => .iInter fun j => .iInter fun _ => .iInter fun _ => entry_meas i j (hJ i j)

theorem base_meas (hJ : ∀ i j, MeasurableSet (J i j)) (n p : ℕ) : MeasurableSet (base J n p) := by
  simp only [base, ofPred_forall]
  exact .iInter fun i => .iInter fun _ => .iInter fun j => .iInter fun _ => .iInter fun _ => .iInter fun _ =>
    .iInter fun _ => entry_meas i j (hJ i j)

theorem near_meas (hJ : ∀ i j, MeasurableSet (J i j)) (n p m : ℕ) : MeasurableSet (near J n p m) := by
  simp only [near, ofPred_forall]
  exact .iInter fun i => .iInter fun _ => .iInter fun _ => entry_meas i m (hJ i p)

/-- Place `0` is the replica `p`, and place `k + 1` is the `k`-th new replica. -/
def place (n p : ℕ) : ℕ → ℕ
  | 0 => p
  | k + 1 => n + k

theorem place_inj (hp : p < n) {j k : ℕ} (h : place n p j = place n p k) : j = k := by
  cases j <;> cases k <;> simp only [place] at h <;> omega

/-- The first replacement is at place `k`. -/
def first (J : ℕ → ℕ → Set ℝ) (n p k : ℕ) : Set Table :=
  base J n p ∩ near J n p (place n p k) ∩ {y | ∀ j < k, y ∉ near J n p (place n p j)}

theorem first_meas (hJ : ∀ i j, MeasurableSet (J i j)) (n p k : ℕ) : MeasurableSet (first J n p k) := by
  refine ((base_meas hJ n p).inter (near_meas hJ n p _)).inter ?_
  simp only [ofPred_forall]
  exact .iInter fun j => .iInter fun _ => (near_meas hJ n p _).compl

theorem first_disjoint : Pairwise fun j k => Disjoint (first J n p j) (first J n p k) := by
  intro j k h
  rcases lt_or_gt_of_ne h with h | h
  · exact disjoint_left.mpr fun y h1 h2 => h2.2 j h h1.1.2
  · exact disjoint_left.mpr fun y h1 h2 => h1.2 k h h2.1.2

/-- No replacement among the first `k` new replicas. -/
def none (J : ℕ → ℕ → Set ℝ) (n p k : ℕ) : Set Table :=
  base J n p ∩ near J n p p ∩ {y | ∀ j < k, y ∉ near J n p (n + j)}

theorem first_law (h : Replicas P ν c) (hJ : ∀ i j, MeasurableSet (J i j)) (hp : p < n) (k : ℕ) :
    P (first J n p k) = P (none J n p k) := by
  set e := Equiv.swap p (place n p k) with he
  have fix (i : ℕ) (hi : i < n) (hi' : i ≠ p) : e i = i := by
    refine Equiv.swap_apply_of_ne_of_ne hi' ?_
    cases k <;> simp only [place] <;> omega
  have nr (y : Table) (m : ℕ) : (fun i j => y (e i) (e j)) ∈ near J n p m ↔ y ∈ near J n p (e m) := by
    refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hi' => ?_
    simp only [fix i hi hi']
  have bs (y : Table) : (fun i j => y (e i) (e j)) ∈ base J n p ↔ y ∈ base J n p := by
    refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj =>
      forall_congr' fun hi' => forall_congr' fun hj' => forall_congr' fun _ => ?_
    simp only [fix i hi hi', fix j hj hj']
  rw [← (h.perm e).measure_preimage (first_meas hJ n p k).nullMeasurableSet]
  congr 1
  ext y
  simp only [first, none, mem_preimage, mem_inter_iff, mem_ofPred_eq, nr, bs]
  rw [show e (place n p k) = p from Equiv.swap_apply_right _ _]
  refine and_congr_right fun _ => ⟨fun H j hj => ?_, fun H j hj => ?_⟩
  · by_cases hjk : j + 1 = k
    · have := H 0 (by omega)
      rwa [show e (place n p 0) = place n p k from Equiv.swap_apply_left _ _, ← hjk] at this
    · have := H (j + 1) (by omega)
      rwa [show e (place n p (j + 1)) = place n p (j + 1) from Equiv.swap_apply_of_ne_of_ne
        (fun h => absurd (place_inj hp (h.trans (show p = place n p 0 from rfl))) (by omega))
        (fun h => hjk (place_inj hp h))] at this
  · cases j with
    | zero =>
      rw [show e (place n p 0) = place n p k from Equiv.swap_apply_left _ _]
      cases k with
      | zero => omega
      | succ k => exact H k (Nat.lt_succ_self k)
    | succ j =>
      rw [show e (place n p (j + 1)) = place n p (j + 1) from Equiv.swap_apply_of_ne_of_ne
        (fun h => absurd (place_inj hp (h.trans (show p = place n p 0 from rfl))) (by omega))
        (fun h => hj.ne (place_inj hp h))]
      exact H j (by omega)

/-- The new replicas so far overlap with `p` below the level `x`. -/
def low (J : ℕ → ℕ → Set ℝ) (n p : ℕ) (x : ℝ) (k : ℕ) : Set Table := conf J n ∩ {y | ∀ j < k, y p (n + j) < x}

theorem low_meas (hJ : ∀ i j, MeasurableSet (J i j)) (n p : ℕ) (x : ℝ) (k : ℕ) : MeasurableSet (low J n p x k) := by
  refine (conf_meas hJ n).inter ?_
  simp only [ofPred_forall]
  exact .iInter fun j => .iInter fun _ => entry_meas p (n + j) measurableSet_Iio

theorem low_within (hp : p < n) (x : ℝ) (k : ℕ) : Within (n + k) (low J n p x k) := fun y z hyz hy =>
  ⟨fun i hi j hj hij => hyz i (by omega) j (by omega) ▸ hy.1 i hi j hj hij,
    fun j hj => hyz p (by omega) (n + j) (by omega) ▸ hy.2 j hj⟩

variable [IsProbabilityMeasure P]

theorem low_step (h : Replicas P ν c) (hJ : ∀ i j, MeasurableSet (J i j)) (hs : ∀ i j, J i j = J j i) (hp : p < n)
    {x : ℝ} (hx : ∀ i < n, i ≠ p → J i p ⊆ Iio x) (k : ℕ) :
    ((n + k : ℕ) - 1 : ℝ) * P.real (low J n p x k) ≤ (n + k : ℕ) * P.real (low J n p x (k + 1)) := by
  have h1 := h.add (low_meas hJ n p x k) (low_within hp x k) (p := p) (by omega) (measurableSet_Iio (a := x))
  have e1 : low J n p x k ∩ {y | y p (n + k) ∈ Iio x} = low J n p x (k + 1) := by
    ext y
    simp only [low, mem_inter_iff, mem_ofPred_eq, mem_Iio, and_assoc]
    refine and_congr_right fun _ => ⟨fun H j hj => ?_, fun H => ⟨fun j hj => H j (by omega), H k (by omega)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact H.1 j h
    · exact H.2
  have e2 (j : ℕ) (hj : j ∈ Finset.range (n + k)) (hjp : p ≠ j) :
      low J n p x k ∩ {y | y p j ∈ Iio x} = low J n p x k := by
    refine inter_eq_left.mpr fun y hy => ?_
    by_cases hjn : j < n
    · exact hx j hjn hjp.symm (hs p j ▸ hy.1 p hp j hjn hjp)
    · have := hy.2 (j - n) (by have := Finset.mem_range.mp hj; omega)
      rwa [Nat.add_sub_cancel' (not_lt.mp hjn)] at this
  have e3 : (∑ j ∈ Finset.range (n + k), if p = j then 0 else P (low J n p x k ∩ {y | y p j ∈ Iio x})) =
      ((n + k - 1 : ℕ) : ℝ≥0∞) * P (low J n p x k) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr (show p < n + k by omega)), if_pos rfl, add_zero,
      Finset.sum_congr rfl fun j hj => by
        rw [if_neg (Finset.ne_of_mem_erase hj).symm, e2 j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm],
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_range.mpr (show p < n + k by omega)), Finset.card_range, nsmul_eq_mul]
  rw [e1, e3] at h1
  have h2 : ((n + k - 1 : ℕ) : ℝ≥0∞) * P (low J n p x k) ≤ ((n + k : ℕ) : ℝ≥0∞) * P (low J n p x (k + 1)) :=
    h1 ▸ le_add_self
  have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  rwa [Nat.cast_sub (show 1 ≤ n + k by omega), Nat.cast_one] at h3

/-- **Duplication.** If the first `n` replicas can be in a configuration, then a copy of the
replica `p` can be added, with an overlap below `x` between the two copies. -/
theorem Replicas.duplicate (h : Replicas P ν c) (hJ : ∀ i j, MeasurableSet (J i j)) (hs : ∀ i j, J i j = J j i)
    (hn : 2 ≤ n) (hp : p < n) {x : ℝ} (hx : ∀ i < n, i ≠ p → J i p ⊆ Iio x) (hpos : P (conf J n) ≠ 0) :
    P (conf J n ∩ near J n p n ∩ {y | y p n < x}) ≠ 0 := by
  intro h0
  have nul (j : ℕ) : P (conf J n ∩ near J n p (n + j) ∩ {y | y p (n + j) < x}) = 0 := by
    have hm : MeasurableSet (conf J n ∩ near J n p n ∩ {y | y p n < x}) :=
      ((conf_meas hJ n).inter (near_meas hJ n p n)).inter (entry_meas p n measurableSet_Iio)
    rw [← h0, ← (h.perm (Equiv.swap n (n + j))).measure_preimage hm.nullMeasurableSet]
    congr 1
    have fix (i : ℕ) (hi : i < n) : Equiv.swap n (n + j) i = i := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
    ext y
    simp only [mem_preimage, mem_inter_iff, mem_ofPred_eq, conf, near, Equiv.swap_apply_left, fix p hp]
    refine and_congr (and_congr ?_ ?_) Iff.rfl
    · refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun k => forall_congr' fun hk => forall_congr' fun _ => ?_
      simp only [fix i hi, fix k hk]
    · refine forall_congr' fun i => forall_congr' fun hi => forall_congr' fun _ => ?_
      simp only [fix i hi]
  have le (k : ℕ) : P.real (low J n p x k) ≤ P.real (first J n p k) := by
    rw [measureReal_def, measureReal_def, first_law h hJ hp k]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_all_iff.mpr fun j => measure_eq_zero_iff_ae_notMem.mp (nul j)] with y hy hl
    refine ⟨⟨fun i hi j hj _ _ hij => hl.1 i hi j hj hij, fun i hi hip => hl.1 i hi p hp hip⟩, fun j hj hnr => ?_⟩
    exact hy j ⟨⟨hl.1, hnr⟩, hl.2 j hj⟩
  have mono (k : ℕ) : ((n:ℝ) - 1) * P.real (conf J n) ≤ ((n + k : ℕ) - 1 : ℝ) * P.real (low J n p x k) := by
    induction k with
    | zero =>
      have : low J n p x 0 = conf J n := by simp [low]
      rw [this, add_zero]
    | succ k ih =>
      refine ih.trans ((low_step h hJ hs hp hx k).trans (le_of_eq ?_))
      push_cast; ring
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have low_bound (k : ℕ) : P.real (conf J n) * (1 / ((k:ℝ) + 1)) ≤ P.real (first J n p k) := by
    refine le_trans ?_ (le k)
    have h1 := mono k
    have h2 : (0:ℝ) < k + 1 := by positivity
    rw [mul_one_div, div_le_iff₀ h2]
    push_cast at h1
    have h3 : 0 ≤ P.real (low J n p x k) := measureReal_nonneg
    have h4 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have h5 : ((n:ℝ) + k - 1) * P.real (low J n p x k) ≤ ((n:ℝ) - 1) * ((k + 1) * P.real (low J n p x k)) := by
      nlinarith [mul_nonneg h4 h3, mul_nonneg (mul_nonneg h4 h3) (by linarith : (0:ℝ) ≤ n - 2)]
    have h6 := h1.trans h5
    have h7 := le_of_mul_le_mul_left h6 (by linarith : (0:ℝ) < n - 1)
    linarith
  have total (K : ℕ) : ∑ k ∈ Finset.range K, P.real (first J n p k) ≤ 1 := by
    rw [← measureReal_biUnion_finset (fun j _ k _ hjk => first_disjoint hjk) fun k _ => first_meas hJ n p k]
    exact measureReal_le_one
  have hq : 0 < P.real (conf J n) := ENNReal.toReal_pos hpos (measure_ne_top _ _)
  obtain ⟨K, hK⟩ := (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (P.real (conf J n))⁻¹).exists
  have h1 : P.real (conf J n) * ∑ k ∈ Finset.range K, 1 / ((k:ℝ) + 1) ≤ 1 := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ => low_bound k).trans (total K)
  have h2 := mul_lt_mul_of_pos_left hK hq
  rw [mul_inv_cancel₀ hq.ne'] at h2
  linarith
end Projection.Clock.Twin
#print axioms Projection.Clock.Twin.Replicas.duplicate
