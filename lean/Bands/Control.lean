import Bands.BandCost
import Bands.HeightLimit
import Bands.PositiveMass

/-! Near-optimal shifts for one price. The recursion is read forward: at each time of a grid the
position is moved by a measurable near-minimizer of the drop, and at the end it is moved out of the
band. The total displacement pays at most the answer of the price, up to any positive error. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Matrix
namespace Band
open Access (Input inputs before Schedule)

/-! ### Near-minimizers -/

/-- A bounded measurable choice of nearly optimal shifts. -/
lemma selection {f : ℝ → ℝ} (hf : Profile f) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε) :
    ∃ ζ : ℝ → ℝ, Measurable ζ ∧ (∃ K, ∀ x, |ζ x| ≤ K) ∧
      ∀ x, f (x + d * ζ x) + d * ζ x ^ 2 ≤ drop d f x + ε := by
  classical
  rcases hd.eq_or_lt with rfl | hd
  · exact ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, fun x => by simp [hε.le]⟩
  let q := TopologicalSpace.denseSeq ℝ
  let g : ℝ → ℝ → ℝ := fun x z => f (x + d * z) + d * z ^ 2
  have hg : ∀ x, Continuous (g x) := fun x =>
    (hf.cont.comp (by fun_prop)).add (by fun_prop)
  have hex : ∀ x, ∃ k, g x (q k) < drop d f x + ε := by
    intro x
    obtain ⟨z, hz⟩ : ∃ z, g x z < drop d f x + ε :=
      exists_lt_of_ciInf_lt (show (⨅ z, g x z) < drop d f x + ε by
        change drop d f x < _; linarith)
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ).exists_mem_open
      (isOpen_lt (hg x) continuous_const) ⟨z, hz⟩
    exact ⟨k, hk⟩
  have hm : ∀ k, MeasurableSet {x | g x (q k) < drop d f x + ε} := fun k =>
    measurableSet_lt (((hf.cont.comp (by fun_prop : Continuous fun x : ℝ => x + d * q k)).add
      continuous_const).measurable) ((hf.drop hd.le).cont.measurable.add_const ε)
  have hfind := measurable_find hex hm
  have hspec : ∀ x, g x (q (Nat.find (hex x))) < drop d f x + ε := fun x => Nat.find_spec (hex x)
  refine ⟨fun x => q (Nat.find (hex x)), (measurable_of_countable q).comp hfind,
    ⟨√((f 0 + ε) / d), fun x => ?_⟩, fun x => (hspec x).le⟩
  refine Real.abs_le_sqrt ?_
  rw [le_div_iff₀ hd]
  have h1 := hspec x
  have h2 := drop_le_self hd.le hf.nonneg x
  have h3 := hf.le_zero x
  have h4 := hf.nonneg (x + d * q (Nat.find (hex x)))
  simp only [g] at h1
  linarith

/-- The shift that leaves the unit band. -/
def push (x : ℝ) : ℝ := if 0 ≤ x then max (1 - x) 0 else -max (1 + x) 0

lemma push_sq (x : ℝ) : push x ^ 2 = (max (1 - |x|) 0) ^ 2 := by
  unfold push
  split_ifs with h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_sq, sub_neg_eq_add]

lemma push_out (x : ℝ) : 1 ≤ |x + push x| := by
  unfold push
  split_ifs with h
  · have := le_max_left (1 - x) 0
    exact le_trans (by linarith) (le_abs_self _)
  · have := le_max_left (1 + x) 0
    exact le_trans (by linarith) (neg_le_abs _)

lemma push_meas : Measurable push := by
  unfold push
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop)
    (by fun_prop)

lemma push_bound (x : ℝ) : |push x| ≤ 1 := by
  rw [← abs_one, ← sq_le_sq, push_sq, one_pow]
  exact pow_le_one₀ (le_max_right _ _) (max_le (by linarith [abs_nonneg x]) zero_le_one)

/-! ### Prices on a grid -/

/-- Stages of equal length `t` with the prices `P n, …, P 1`. -/
def stages (t : ℝ) (P : ℕ → ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n + 1 => (t, P (n + 1)) :: stages t P n

lemma stages_steps {t : ℝ} {P : ℕ → ℝ} (ht : 0 < t) {n : ℕ} (hP : ∀ j ≤ n, 0 < P j)
    (hm : ∀ j < n, P j ≤ P (j + 1)) {q : ℝ} (hq : P n ≤ q) : Steps q (stages t P n) := by
  induction n generalizing q with
  | zero => trivial
  | succ n ih => exact ⟨ht, hP _ le_rfl, hq,
      ih (fun j hj => hP j (by omega)) (fun j hj => hm j (by omega)) (hm n (Nat.lt_succ_self n))⟩

lemma stages_span (t : ℝ) (P : ℕ → ℝ) (n : ℕ) : span (stages t P n) = n * t := by
  induction n with
  | zero => simp [stages]
  | succ n ih => rw [stages, span_cons, ih]; push_cast; ring

lemma stages_budget (t : ℝ) (P : ℕ → ℝ) (n : ℕ) :
    budget (stages t P n) = t * ∑ j ∈ Finset.range n, P (j + 1) := by
  induction n with
  | zero => simp [stages]
  | succ n ih => rw [stages, budget_cons, ih, Finset.sum_range_succ]; ring

/-- The value functions at the grid times. -/
lemma values {t : ℝ} (ht : 0 ≤ t) {P : ℕ → ℝ} (n : ℕ) (hP : ∀ j ≤ n + 1, 0 < P j)
    (hm : ∀ j ≤ n, P j ≤ P (j + 1)) {f : ℝ → ℝ} (hf : Profile f) :
    ∃ V : ℕ → ℝ → ℝ, V (n + 1) = f ∧ (∀ j ≤ n + 1, Profile (V j)) ∧
      (∀ j ≤ n, V j = drop (1 / P j - 1 / P (j + 1)) (heat t (V (j + 1)))) ∧
      V 0 = drop (1 / P 0 - 1 / P 1) (evolve (stages t P n) (P (n + 1)) (heat t f)) := by
  induction n generalizing f with
  | zero =>
    have h0 := drop_size (hP 0 (by omega)) (hm 0 le_rfl)
    refine ⟨fun j => if j = 0 then drop (1 / P 0 - 1 / P 1) (heat t f) else f, by simp, ?_, ?_, ?_⟩
    · intro j _
      by_cases h : j = 0
      · simp only [if_pos h]; exact (hf.heat ht).drop h0
      · simp only [if_neg h]; exact hf
    · intro j hj
      obtain rfl : j = 0 := by omega
      simp
    · simp [stages, evolve]
  | succ n ih =>
    have h0 := drop_size (hP (n + 1) (by omega)) (hm (n + 1) le_rfl)
    obtain ⟨V, v1, v2, v3, v4⟩ := ih (fun j hj => hP j (by omega)) (fun j hj => hm j (by omega))
      ((hf.heat ht).drop h0)
    have e : ∀ j ≤ n + 1, Function.update V (n + 1 + 1) f j = V j := fun j hj =>
      Function.update_of_ne (by omega) _ _
    refine ⟨Function.update V (n + 1 + 1) f, Function.update_self .., ?_, ?_, ?_⟩
    · intro j hj
      rcases Nat.lt_or_ge (n + 1) j with h | h
      · obtain rfl : j = n + 1 + 1 := by omega
        rwa [Function.update_self]
      · rw [e j h]; exact v2 j h
    · intro j hj
      rw [e j hj]
      rcases Nat.lt_or_ge n j with h | h
      · obtain rfl : j = n + 1 := by omega
        rw [Function.update_self, v1]
      · rw [e (j + 1) (by omega)]; exact v3 j h
    · rw [e 0 (by omega), v4]; rfl

/-! ### The controlled walk -/

section walk
variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- Sum of the first `n` increments. -/
def walk (n : ℕ) (p : Input 1 J) : ℝ :=
  ∑ j ∈ Finset.range n, if h : j < J then p.2 ⟨j, h⟩ 0 else 0

variable (c : ℕ → ℝ) (ζ : ℕ → ℝ → ℝ) (ρ : ℝ)

/-- Position after `n` steps, when the shift `c j * ζ j x` is made at position `x` before step `j`. -/
def spot : ℕ → Input 1 J → ℝ
  | 0 => fun _ => 0
  | j + 1 => fun p => spot j p + c j * ζ j (spot j p) +
      ρ * (if h : j < J then p.2 ⟨j, h⟩ 0 else 0)

variable {c ζ ρ}

lemma spot_meas (hζ : ∀ j, Measurable (ζ j)) (n : ℕ) :
    Measurable[before 1 J n] (spot (J := J) c ζ ρ n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h := ih.mono (Access.before_mono 1 J (Nat.le_succ n)) le_rfl
    exact (h.add (((hζ n).comp h).const_mul _)).add ((increment_meas n).const_mul _)

lemma spot_eq (n : ℕ) (p : Input 1 J) :
    spot c ζ ρ n p = ρ * walk n p + ∑ j ∈ Finset.range n, c j * ζ j (spot c ζ ρ j p) := by
  induction n with
  | zero => simp [spot, walk]
  | succ n ih =>
    rw [Finset.sum_range_succ, walk, Finset.sum_range_succ, mul_add]
    have e : spot c ζ ρ (n + 1) p = spot c ζ ρ n p + c n * ζ n (spot c ζ ρ n p) +
      ρ * (if h : n < J then p.2 ⟨n, h⟩ 0 else 0) := rfl
    rw [e, ih, walk]; ring

lemma bounded_memLp {Y : Input 1 J → ℝ} (hY : Measurable Y) {K : ℝ} (hK : ∀ p, |Y p| ≤ K) :
    MemLp Y 2 (inputs J S) :=
  MemLp.of_bound hY.aestronglyMeasurable K (Eventually.of_forall hK)

/-- The value functions along the walk bound the cost of the shifts. -/
lemma walk_value (hS : Schedule J S) {V : ℕ → ℝ → ℝ} {n : ℕ} (hn : n ≤ J) {t ε : ℝ}
    (ht : ∀ j < n, ρ ^ 2 * (S (j + 1) - S j) 0 0 = t) (hV : ∀ j ≤ n, Profile (V j))
    (hζ : ∀ j, Measurable (ζ j)) (hK : ∀ j, ∃ K, ∀ x, |ζ j x| ≤ K)
    (hs : ∀ j < n, ∀ x, heat t (V (j + 1)) (x + c j * ζ j x) + c j * ζ j x ^ 2 ≤ V j x + ε) :
    ∫ p, V n (spot c ζ ρ n p) ∂(inputs J S) +
      ∑ j ∈ Finset.range n, c j * ∫ p, ζ j (spot c ζ ρ j p) ^ 2 ∂(inputs J S) ≤
        V 0 0 + n * ε := by
  induction n with
  | zero => simp [spot]
  | succ n ih =>
    have h1 := ih (by omega) (fun j hj => ht j (by omega)) (fun j hj => hV j (by omega))
      fun j hj => hs j (by omega)
    have hm := (spot_meas (J := J) (c := c) (ρ := ρ) hζ n)
    have hm' := hm.mono (Access.before_le 1 J n) le_rfl
    have hY : Measurable[before 1 J n] fun p : Input 1 J =>
        spot c ζ ρ n p + c n * ζ n (spot c ζ ρ n p) :=
      hm.add (((hζ n).comp hm).const_mul _)
    have hY' := hY.mono (Access.before_le 1 J n) le_rfl
    have hj : n < J := by omega
    have h2 := fresh ⟨n, hj⟩ hY (hV (n + 1) le_rfl) hS ρ
    simp only at h2
    rw [ht n (Nat.lt_succ_self n)] at h2
    have e : ∀ p : Input 1 J, spot c ζ ρ (n + 1) p =
        spot c ζ ρ n p + c n * ζ n (spot c ζ ρ n p) + ρ * p.2 ⟨n, hj⟩ 0 := fun p => by
      simp only [spot, dif_pos hj]
    simp_rw [e]
    rw [h2, Finset.sum_range_succ]
    have t0 : 0 ≤ t := by
      rw [← ht n (Nat.lt_succ_self n)]
      exact mul_nonneg (sq_nonneg _) (hS.mono n hj).diag_nonneg
    have b : ∀ {f : ℝ → ℝ}, Profile f → ∀ {Y : Input 1 J → ℝ}, Measurable Y →
        Integrable (fun p => f (Y p)) (inputs J S) := fun hf _ hYm =>
      Integrable.of_bound (hf.cont.measurable.comp hYm).aestronglyMeasurable _
        (Eventually.of_forall fun _ => hf.bound _)
    have i1 := b ((hV (n + 1) le_rfl).heat t0) hY'
    obtain ⟨K, hK⟩ := hK n
    have i2 : Integrable (fun p : Input 1 J => c n * ζ n (spot c ζ ρ n p) ^ 2) (inputs J S) :=
      (bounded_memLp ((hζ n).comp hm') fun p => hK _).integrable_sq.const_mul _
    have i3 := b (hV n (Nat.le_succ n)) hm'
    have h3 : ∫ p, heat t (V (n + 1)) (spot c ζ ρ n p + c n * ζ n (spot c ζ ρ n p))
          ∂(inputs J S) + c n * ∫ p, ζ n (spot c ζ ρ n p) ^ 2 ∂(inputs J S) ≤
        ∫ p, V n (spot c ζ ρ n p) ∂(inputs J S) + ε := by
      rw [← integral_const_mul, ← integral_add i1 i2]
      have h4 := integral_mono (i1.add i2) (i3.add (integrable_const ε)) fun p =>
        hs n (Nat.lt_succ_self n) (spot c ζ ρ n p)
      refine h4.trans (le_of_eq ?_)
      change ∫ p, (V n (spot c ζ ρ n p) + ε) ∂(inputs J S) = _
      rw [integral_add i3 (integrable_const ε)]
      simp
    push_cast
    linarith

end walk

/-! ### The cost of a sum of shifts -/

section cost
variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ} {D : Input 1 J → Fin 1 → ℝ} {P : ℕ → ℝ}

/-- What is known early does not see later innovations. -/
lemma rate_later (hD : MemLp D 2 (inputs J S)) {i j : ℕ} (hij : i ≤ j) {g : Input 1 J → ℝ}
    (hg : MemLp g 2 (inputs J S)) (hgm : StronglyMeasurable[before 1 J i] g) (κ : ℝ) :
    ∫ p, g p * rate J S D P κ j p ∂(inputs J S) = ∫ p, g p * rate J S D P κ i p ∂(inputs J S) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    rw [← ih]
    have i1 : Integrable (fun p => g p * rate J S D P κ j p) (inputs J S) :=
      hg.integrable_mul (rate_memLp hD j)
    have i2 : Integrable (fun p => g p * pred J S D (j + 1) p) (inputs J S) :=
      hg.integrable_mul (pred_memLp hD (j + 1))
    have i3 : Integrable (fun p => g p * pred J S D j p) (inputs J S) :=
      hg.integrable_mul (pred_memLp hD j)
    have e : ∀ p, g p * rate J S D P κ (j + 1) p = g p * rate J S D P κ j p +
        P (j + 1) * κ * (g p * pred J S D (j + 1) p - g p * pred J S D j p) := fun p => by
      simp only [rate]; ring
    have i4 : Integrable (fun p => P (j + 1) * κ *
        (g p * pred J S D (j + 1) p - g p * pred J S D j p)) (inputs J S) :=
      (i2.sub i3).const_mul _
    simp_rw [e]
    rw [integral_add i1 i4, integral_const_mul, integral_sub i2 i3,
      pull_pred hD (by omega) hg hgm, pull_pred hD hij hg hgm, sub_self, mul_zero, add_zero]

/-- The displacement against the rate gives the price of the innovations. -/
lemma rate_total (hD : MemLp D 2 (inputs J S)) (n : ℕ) :
    ∫ p, D p 0 * rate J S D P 1 n p ∂(inputs J S) =
      P 0 * explained J S D 0 +
        ∑ j ∈ Finset.range n, P (j + 1) * (explained J S D (j + 1) - explained J S D j) := by
  have hd := coord_memLp hD
  have he : ∀ j, ∫ p, D p 0 * pred J S D j p ∂(inputs J S) = explained J S D j := by
    intro j
    have h := pull_pred hD le_rfl (pred_memLp hD j) (pred_meas j)
    unfold explained
    simp_rw [sq]
    rw [h]
    exact integral_congr_ae (Eventually.of_forall fun p => mul_comm _ _)
  induction n with
  | zero =>
    have e : ∀ p, D p 0 * rate J S D P 1 0 p = P 0 * (D p 0 * pred J S D 0 p) := fun p => by
      simp only [rate]; ring
    simp_rw [e]
    rw [integral_const_mul, he]; simp
  | succ n ih =>
    have i1 : Integrable (fun p => D p 0 * rate J S D P 1 n p) (inputs J S) :=
      hd.integrable_mul (rate_memLp hD n)
    have i2 : Integrable (fun p => D p 0 * pred J S D (n + 1) p) (inputs J S) :=
      hd.integrable_mul (pred_memLp hD (n + 1))
    have i3 : Integrable (fun p => D p 0 * pred J S D n p) (inputs J S) :=
      hd.integrable_mul (pred_memLp hD n)
    have e : ∀ p, D p 0 * rate J S D P 1 (n + 1) p = D p 0 * rate J S D P 1 n p +
        P (n + 1) * (D p 0 * pred J S D (n + 1) p - D p 0 * pred J S D n p) := fun p => by
      simp only [rate]; ring
    have i4 : Integrable (fun p => P (n + 1) *
        (D p 0 * pred J S D (n + 1) p - D p 0 * pred J S D n p)) (inputs J S) :=
      (i2.sub i3).const_mul _
    simp_rw [e]
    rw [integral_add i1 i4, integral_const_mul, integral_sub i2 i3, he, he,
      ih, Finset.sum_range_succ, add_assoc]

/-- A displacement assembled from shifts pays at most the charges of the shifts. -/
theorem shifts_pay (hD : MemLp D 2 (inputs J S)) {n : ℕ} (hP : ∀ j ≤ n, 0 < P j)
    (hm : ∀ j < n, P j ≤ P (j + 1)) {z : ℕ → Input 1 J → ℝ} {y : Input 1 J → ℝ}
    (hz : ∀ j < n, MemLp (z j) 2 (inputs J S))
    (hzm : ∀ j < n, StronglyMeasurable[before 1 J j] (z j)) (hy : MemLp y 2 (inputs J S))
    (hsum : ∀ p, D p 0 = ∑ j ∈ Finset.range n, (1 / P j - 1 / P (j + 1)) * z j p + y p) :
    P 0 * explained J S D 0 +
        ∑ j ∈ Finset.range n, P (j + 1) * (explained J S D (j + 1) - explained J S D j) ≤
      ∑ j ∈ Finset.range n, (1 / P j - 1 / P (j + 1)) * ∫ p, z j p ^ 2 ∂(inputs J S) +
        P n * ∫ p, y p ^ 2 ∂(inputs J S) := by
  set Q := rate J S D P 1 with hQ
  set c : ℕ → ℝ := fun j => 1 / P j - 1 / P (j + 1) with hc
  have hc0 : ∀ j < n, 0 ≤ c j := fun j hj => drop_size (hP j hj.le) (hm j hj)
  have hPn := hP n le_rfl
  set C := P 0 * explained J S D 0 +
    ∑ j ∈ Finset.range n, P (j + 1) * (explained J S D (j + 1) - explained J S D j) with hC
  have q2 : ∀ j, MemLp (Q j) 2 (inputs J S) := rate_memLp hD
  -- squares of the rates
  have h1 := shift_cost (P := P) (e := explained J S D) (k := 1)
    (q := fun j => ∫ p, Q j p ^ 2 ∂(inputs J S)) n hP
    (by
      simp only [hQ, rate, explained]
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring))
    fun j _ => by
      have := rate_sq (P := P) (κ := 1) hD j
      rw [one_pow] at this
      exact this
  rw [one_mul, ← hC] at h1
  -- products
  have h2 : C = ∑ j ∈ Finset.range n, c j * ∫ p, z j p * Q j p ∂(inputs J S) +
      ∫ p, y p * Q n p ∂(inputs J S) := by
    rw [hC, ← rate_total hD n]
    have i1 : ∀ j ∈ Finset.range n,
        Integrable (fun p => c j * (z j p * Q n p)) (inputs J S) := fun j hj =>
      ((hz j (Finset.mem_range.1 hj)).integrable_mul (q2 n)).const_mul _
    have i2 : Integrable (fun p => y p * Q n p) (inputs J S) := hy.integrable_mul (q2 n)
    have e : ∀ p, D p 0 * rate J S D P 1 n p =
        ∑ j ∈ Finset.range n, c j * (z j p * Q n p) + y p * Q n p := fun p => by
      rw [hsum p, add_mul, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by simp only [hc]; ring
    simp_rw [e]
    rw [integral_add (integrable_finsetSum _ i1) i2, integral_finsetSum _ i1]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.1 hj
    rw [integral_const_mul, rate_later hD hj.le (hz j hj) (hzm j hj) 1]
  -- completing squares
  have h3 : ∀ j ∈ Finset.range n, 2 * (c j * ∫ p, z j p * Q j p ∂(inputs J S)) ≤
      c j * ∫ p, z j p ^ 2 ∂(inputs J S) + c j * ∫ p, Q j p ^ 2 ∂(inputs J S) := fun j hj => by
    have hj := Finset.mem_range.1 hj
    have i1 : Integrable (fun p => z j p ^ 2) (inputs J S) := (hz j hj).integrable_sq
    have i2 : Integrable (fun p => Q j p ^ 2) (inputs J S) := (q2 j).integrable_sq
    have i3 : Integrable (fun p => 2 * (z j p * Q j p)) (inputs J S) :=
      ((hz j hj).integrable_mul (q2 j)).const_mul 2
    have h4 := integral_mono i3 (i1.add i2) fun p => by
      simp only [Pi.add_apply]; nlinarith [sq_nonneg (z j p - Q j p)]
    change _ ≤ ∫ p, (z j p ^ 2 + Q j p ^ 2) ∂(inputs J S) at h4
    rw [integral_add i1 i2, integral_const_mul] at h4
    nlinarith [hc0 j hj]
  have h5 : 2 * ∫ p, y p * Q n p ∂(inputs J S) ≤
      P n * ∫ p, y p ^ 2 ∂(inputs J S) + (∫ p, Q n p ^ 2 ∂(inputs J S)) / P n := by
    have i1 : Integrable (fun p => P n * y p ^ 2) (inputs J S) := hy.integrable_sq.const_mul _
    have i2 : Integrable (fun p => Q n p ^ 2 / P n) (inputs J S) :=
      (q2 n).integrable_sq.div_const _
    have i3 : Integrable (fun p => 2 * (y p * Q n p)) (inputs J S) :=
      (hy.integrable_mul (q2 n)).const_mul 2
    have h4 := integral_mono i3 (i1.add i2) fun p => by
      simp only [Pi.add_apply]
      have h6 : 0 ≤ (P n * y p - Q n p) ^ 2 / P n := by positivity
      have h7 : (P n * y p - Q n p) ^ 2 / P n =
          P n * y p ^ 2 - 2 * (y p * Q n p) + Q n p ^ 2 / P n := by field_simp; ring
      rw [h7] at h6; linarith
    change _ ≤ ∫ p, (P n * y p ^ 2 + Q n p ^ 2 / P n) ∂(inputs J S) at h4
    rwa [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_div] at h4
  have h6 := Finset.sum_le_sum h3
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h6
  linarith

end cost

/-- **Near-optimal displacement for one price** on a grid of `n + 1` equal steps. -/
theorem price_control {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ} (hS : Schedule J S) {n : ℕ}
    (hn : n + 1 ≤ J) (hgrid : ∀ j ≤ n, S (j + 1) 0 0 - S j 0 0 = 1 / ((n : ℝ) + 1)) {a : ℝ}
    (ha : 0 < a) {P : ℕ → ℝ} (hP : ∀ j ≤ n + 1, 0 < P j) (hm : ∀ j ≤ n, P j ≤ P (j + 1)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Y : Input 1 J → ℝ, Measurable[before 1 J (n + 1)] Y ∧ (∃ K, ∀ p, |Y p| ≤ K) ∧
      (∀ p, a ≤ |walk (n + 1) p + Y p|) ∧
      P 0 * explained J S (fun p _ => Y p) 0 + ∑ j ∈ Finset.range (n + 1), P (j + 1) *
          (explained J S (fun p _ => Y p) (j + 1) - explained J S (fun p _ => Y p) j) ≤
        a ^ 2 * (answer (stages (1 / a ^ 2 / ((n : ℝ) + 1)) P (n + 1)) 0 + ε) := by
  set t := 1 / a ^ 2 / ((n : ℝ) + 1) with ht
  have ht0 : 0 < t := by positivity
  have hPn := hP (n + 1) le_rfl
  obtain ⟨V, v1, v2, v3, v4⟩ := values ht0.le n hP hm (base_profile hPn.le zero_le_one)
  set c : ℕ → ℝ := fun j => 1 / P j - 1 / P (j + 1) with hc
  have hc0 : ∀ j ≤ n, 0 ≤ c j := fun j hj => drop_size (hP j (by omega)) (hm j hj)
  set ε' := ε / ((n : ℝ) + 1) with hε'
  have hε0 : 0 < ε' := by positivity
  have hsel : ∀ j, ∃ ζ : ℝ → ℝ, Measurable ζ ∧ (∃ K, ∀ x, |ζ x| ≤ K) ∧ (j ≤ n → ∀ x,
      heat t (V (j + 1)) (x + c j * ζ x) + c j * ζ x ^ 2 ≤ V j x + ε') := by
    intro j
    by_cases hj : j ≤ n
    · obtain ⟨ζ, z1, z2, z3⟩ := selection ((v2 (j + 1) (by omega)).heat ht0.le) (hc0 j hj) hε0
      exact ⟨ζ, z1, z2, fun _ => by rw [v3 j hj]; exact z3⟩
    · exact ⟨fun _ => 0, measurable_const, ⟨0, by simp⟩, fun h => absurd h hj⟩
  choose ζ z1 z2 z3 using hsel
  set X : ℕ → Input 1 J → ℝ := spot c ζ (1 / a) with hX
  have hXm : ∀ j, Measurable[before 1 J j] (X j) := fun j => spot_meas z1 j
  have hval := walk_value (S := S) hS hn (c := c) (ρ := 1 / a) (t := t) (ε := ε')
    (fun j hj => by
      have := hgrid j (by omega)
      rw [Matrix.sub_apply, this, ht]; ring) (fun j hj => v2 j hj) z1 z2
    fun j hj => z3 j (by omega)
  -- the displacement
  set Y : Input 1 J → ℝ := fun p =>
    ∑ j ∈ Finset.range (n + 1), c j * (a * ζ j (X j p)) + a * push (X (n + 1) p) with hY
  have hle := Access.before_mono 1 J
  have hYm : Measurable[before 1 J (n + 1)] Y := by
    refine Measurable.add (Finset.measurable_fun_sum _ fun j hj => ?_)
      ((push_meas.comp (hXm (n + 1))).const_mul _)
    have hj := Finset.mem_range.1 hj
    exact ((((z1 j).comp (hXm j)).mono (hle hj.le) le_rfl).const_mul _).const_mul _
  have hYb : ∃ K, ∀ p, |Y p| ≤ K := by
    choose K hK using z2
    refine ⟨∑ j ∈ Finset.range (n + 1), |c j| * (a * K j) + a * 1, fun p => ?_⟩
    refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ?_)) ?_)
    · rw [abs_mul, abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK j _) ha.le) (abs_nonneg _)
    · rw [abs_mul, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (push_bound _) ha.le
  have hYm' := hYm.mono (Access.before_le 1 J (n + 1)) le_rfl
  refine ⟨Y, hYm, hYb, fun p => ?_, ?_⟩
  · have h1 := spot_eq (J := J) (c := c) (ζ := ζ) (ρ := 1 / a) (n + 1) p
    have h2 : walk (n + 1) p + Y p = a * (X (n + 1) p + push (X (n + 1) p)) := by
      have h3 : a * X (n + 1) p = walk (n + 1) p +
          ∑ j ∈ Finset.range (n + 1), c j * (a * ζ j (X j p)) := by
        rw [hX, h1, mul_add, ← mul_assoc, mul_one_div_cancel ha.ne', one_mul, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [mul_add, h3, hY]; ring
    rw [h2, abs_mul, abs_of_pos ha]
    exact le_mul_of_one_le_right ha.le (push_out _)
  · obtain ⟨K, hK⟩ := hYb
    have hD : MemLp (fun p (_ : Fin 1) => Y p) 2 (inputs J S) :=
      MemLp.of_bound (measurable_pi_iff.2 fun _ => hYm').aestronglyMeasurable (max K 0)
        (Eventually.of_forall fun p => (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun _ =>
          (hK p).trans (le_max_left _ _))
    have hXm' : ∀ j, Measurable (X j) := fun j => (hXm j).mono (Access.before_le 1 J j) le_rfl
    have hpay := shifts_pay (S := S) hD (n := n + 1) (P := P) hP
      (fun j hj => hm j (by omega)) (z := fun j p => a * ζ j (X j p))
      (y := fun p => a * push (X (n + 1) p))
      (fun j _ => by
        obtain ⟨K, hK⟩ := z2 j
        exact (bounded_memLp ((z1 j).comp (hXm' j)) fun p => hK _).const_mul a)
      (fun j _ => ((((z1 j).comp (hXm j)).const_mul a).stronglyMeasurable))
      ((bounded_memLp (push_meas.comp (hXm' (n + 1))) fun p => push_bound _).const_mul a)
      fun p => rfl
    refine hpay.trans ?_
    have e1 : ∀ j, ∫ p, (a * ζ j (X j p)) ^ 2 ∂(inputs J S) =
        a ^ 2 * ∫ p, ζ j (X j p) ^ 2 ∂(inputs J S) := fun j => by
      simp_rw [mul_pow]; exact integral_const_mul _ _
    have e2 : P (n + 1) * ∫ p, (a * push (X (n + 1) p)) ^ 2 ∂(inputs J S) =
        a ^ 2 * ∫ p, V (n + 1) (X (n + 1) p) ∂(inputs J S) := by
      rw [v1]
      simp_rw [mul_pow, push_sq, base]
      rw [integral_const_mul, integral_const_mul]; ring
    rw [e2]
    simp_rw [e1]
    have e3 : ∑ j ∈ Finset.range (n + 1), (1 / P j - 1 / P (j + 1)) *
          (a ^ 2 * ∫ p, ζ j (X j p) ^ 2 ∂(inputs J S)) =
        a ^ 2 * ∑ j ∈ Finset.range (n + 1), c j * ∫ p, ζ j (X j p) ^ 2 ∂(inputs J S) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by simp only [hc]; ring
    rw [e3, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg a)
    have h5 : V 0 0 ≤ answer (stages t P (n + 1)) 0 := by
      rw [v4]
      exact drop_le_self (hc0 0 (Nat.zero_le _)) (evolve_profile (stages_steps ht0
        (fun j hj => hP j (by omega)) (fun j hj => hm j (by omega)) (hm n le_rfl))
        ((base_profile hPn.le zero_le_one).heat ht0.le)).nonneg 0
    have h6 : ((n + 1 : ℕ) : ℝ) * ε' = ε := by
      rw [hε']; push_cast; field_simp
    rw [h6] at hval
    linarith

/-- The answer of a list of stages is at most the height times its integral. -/
lemma answer_le_peak {T q : ℝ} {L : List (ℝ × ℝ)} (hL : Steps q L) (hne : L ≠ [])
    (hs : span L = T) (x : ℝ) : answer L x ≤ peak T * budget L := by
  obtain ⟨⟨t, p⟩, M, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2, h3, h4⟩ := hL
  have hB : 0 < budget ((t, p) :: M) := by
    rw [budget_cons]
    exact add_pos_of_pos_of_nonneg (mul_pos h1 h2) (h4.budget_nonneg h2)
  set b := budget ((t, p) :: M) with hb
  have hb' : 0 < b⁻¹ := inv_pos.2 hB
  have h5 : IsPrice T (((t, p) :: M).map fun s => (s.1, b⁻¹ * s.2)) := by
    refine isPrice_cons h1 (mul_pos hb' h2) (steps_smul hb' h4) ?_ ?_
    · rw [span_smul]; simpa using hs
    · rw [budget_smul]
      have : t * (b⁻¹ * p) + b⁻¹ * budget M = b⁻¹ * b := by rw [hb, budget_cons]; ring
      rw [this, inv_mul_cancel₀ hB.ne']
  have h6 := le_peak h5 x
  rw [answer_smul hb'] at h6
  simp only at h6
  rw [inv_mul_le_iff₀ hB] at h6
  linarith

end Band
