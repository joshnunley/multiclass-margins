import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.MetricSpace.Lipschitz
/-! A countable family of bounded Lipschitz functions. Every bounded
Lipschitz function is approached from below by members of the family,
uniformly on compact sets. The family decides weak convergence. -/
open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology BoundedContinuousFunction ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {T : Type*} [PseudoMetricSpace T]

/-- Bounded and Lipschitz, with real constants. -/
structure BL (L B : ℝ) (f : T → ℝ) : Prop where
  lip : ∀ x y, f x ≤ f y + L * dist x y
  bdd : ∀ x, |f x| ≤ B

theorem BL.nonneg {L B : ℝ} {f : T → ℝ} (h : BL L B f) (x : T) : 0 ≤ B := (abs_nonneg _).trans (h.bdd x)

theorem BL.lipschitz {L B : ℝ} {f : T → ℝ} (h : BL L B f) : LipschitzWith L.toNNReal f :=
  LipschitzWith.of_le_add_mul _ fun x y => (h.lip x y).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) dist_nonneg))

/-- The largest of `-b` and finitely many cones of slope `l`. -/
def cone (b l : ℝ) (s : List (T × ℝ)) (x : T) : ℝ := s.foldr (fun p v => max (p.2 - l * dist x p.1) v) (-b)

theorem cone_ge_base (b l : ℝ) (s : List (T × ℝ)) (x : T) : -b ≤ cone b l s x := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih => exact ih.trans (le_max_right _ _)

theorem cone_ge {b l : ℝ} {s : List (T × ℝ)} {p : T × ℝ} (hp : p ∈ s) (x : T) :
    p.2 - l * dist x p.1 ≤ cone b l s x := by
  induction s with
  | nil => simp at hp
  | cons q s ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem cone_le {b l : ℝ} {s : List (T × ℝ)} {x : T} {c : ℝ} (h0 : -b ≤ c)
    (h : ∀ p ∈ s, p.2 - l * dist x p.1 ≤ c) : cone b l s x ≤ c := by
  induction s with
  | nil => exact h0
  | cons q s ih =>
    exact max_le (h q List.mem_cons_self) (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem cone_BL {b l : ℝ} (hb : 0 ≤ b) (hl : 0 ≤ l) {s : List (T × ℝ)} (hs : ∀ p ∈ s, p.2 ≤ b) :
    BL l b (cone b l s) where
  lip x y := by
    refine cone_le ?_ fun p hp => ?_
    · have := cone_ge_base b l s y
      have := mul_nonneg hl (dist_nonneg (x := x) (y := y))
      linarith
    · have h1 := cone_ge (b := b) (l := l) hp y
      have h2 := dist_triangle_left y p.1 x
      nlinarith
  bdd x := by
    rw [abs_le]
    refine ⟨cone_ge_base b l s x, cone_le (by linarith) fun p hp => ?_⟩
    have := mul_nonneg hl (dist_nonneg (x := x) (y := p.1))
    linarith [hs p hp]

/-- The countable family: rational parameters and vertices in a dense sequence. -/
def member [Nonempty T] (u : ℕ → T) (i : ℕ × ℕ × List (ℕ × ℚ)) : T → ℝ :=
  cone (i.1 : ℝ) (i.2.1 : ℝ) (i.2.2.map fun p => (u p.1, min (p.2 : ℝ) i.1))

theorem member_BL [Nonempty T] (u : ℕ → T) (i : ℕ × ℕ × List (ℕ × ℚ)) :
    BL (i.2.1 : ℝ) (i.1 : ℝ) (member u i) := by
  refine cone_BL (Nat.cast_nonneg _) (Nat.cast_nonneg _) fun p hp => ?_
  obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp
  exact min_le_right _ _

/-- Approximation from below. -/
theorem member_below [Nonempty T] {u : ℕ → T} (hu : DenseRange u) {L B : ℝ} {f : T → ℝ} (hf : BL L B f)
    {K : Set T} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ i, (∀ x, member u i x ≤ f x) ∧ (∀ x ∈ K, f x - ε ≤ member u i x) ∧ (i.1 : ℝ) ≤ |B| + 1 := by
  set b : ℕ := ⌈|B|⌉₊ with hb
  set l : ℕ := ⌈|L|⌉₊ with hl
  have hbB : B ≤ b := (le_abs_self B).trans (Nat.le_ceil _)
  have hlL : L ≤ l := (le_abs_self L).trans (Nat.le_ceil _)
  have hl0 : (0:ℝ) ≤ l := Nat.cast_nonneg _
  set r : ℝ := ε / (4 * (l + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hlr : (l : ℝ) * r ≤ ε / 4 := by
    have : (l + 1 : ℝ) * r = ε / 4 := by rw [hr]; field_simp
    nlinarith
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun k : ℕ => ball (u k) r) (fun _ => isOpen_ball) (by
    intro x _
    obtain ⟨k, hk⟩ := hu.exists_dist_lt x hr0
    exact mem_iUnion.mpr ⟨k, mem_ball.mpr hk⟩)
  have hq (k : ℕ) : ∃ q : ℚ, f (u k) - ε / 4 < q ∧ (q : ℝ) < f (u k) := exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  refine ⟨(b, l, t.toList.map fun k => (k, q k)), ?_, ?_, ?_⟩
  · intro x
    refine cone_le ?_ fun p hp => ?_
    · have := (abs_le.mp (hf.bdd x)).1; simp only; linarith
    · simp only [List.map_map, List.mem_map] at hp
      obtain ⟨k, -, rfl⟩ := hp
      have h1 := hf.lip (u k) x
      have h2 := mul_le_mul_of_nonneg_right hlL (dist_nonneg (x := x) (y := u k))
      rw [dist_comm (u k) x] at h1
      have h3 := min_le_left (q k : ℝ) b
      simp only [Function.comp]
      linarith [hq2 k]
  · intro x hx
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp (ht hx)
    have h0 : ((u k, min (q k : ℝ) b) : T × ℝ) ∈
        (t.toList.map fun k => (k, q k)).map fun p => (u p.1, min (p.2 : ℝ) b) := by
      rw [List.map_map]; exact List.mem_map.mpr ⟨k, Finset.mem_toList.mpr hk, rfl⟩
    have h1 := cone_ge (b := (b:ℝ)) (l := (l:ℝ)) h0 x
    have h2 : (q k : ℝ) ≤ b := (hq2 k).le.trans ((le_abs_self _).trans ((hf.bdd _).trans hbB))
    simp only [min_eq_left h2] at h1
    have h3 := hf.lip x (u k)
    have h4 : dist x (u k) ≤ r := (mem_ball.mp hxk).le
    have h5 := mul_le_mul_of_nonneg_right hlL (dist_nonneg (x := x) (y := u k))
    have h6 := mul_le_mul_of_nonneg_left h4 hl0
    refine le_trans ?_ (h1.trans (le_of_eq ?_))
    · linarith [hq1 k]
    · rfl
  · exact (Nat.ceil_lt_add_one (abs_nonneg B)).le

variable [MeasurableSpace T] [OpensMeasurableSpace T]

theorem BL.integrable {L B : ℝ} {f : T → ℝ} (h : BL L B f) (μ : Measure T) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound h.lipschitz.continuous.measurable.aestronglyMeasurable B
    (Eventually.of_forall fun x => h.bdd x)

theorem BL.neg {L B : ℝ} {f : T → ℝ} (h : BL L B f) : BL L B (fun x => -f x) where
  lip x y := by have := h.lip y x; rw [dist_comm] at this; linarith
  bdd x := by rw [abs_neg]; exact h.bdd x

/-- One-sided comparison of integrals with a member of the family. -/
theorem member_integral [Nonempty T] [ProperSpace T] {u : ℕ → T} (hu : DenseRange u) {L B : ℝ} {f : T → ℝ}
    (hf : BL L B f) (μ : Measure T) [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 < ε) :
    ∃ i, (∀ x, member u i x ≤ f x) ∧ ∫ x, f x ∂μ - ε ≤ ∫ x, member u i x ∂μ := by
  let o : T := Classical.arbitrary T
  set M : ℝ := 2 * (|B| + 1) with hM
  have hM0 : 0 < M := by positivity
  have hB := hf.nonneg o
  obtain ⟨R, hR⟩ : ∃ R : ℝ, μ.real (closedBall o R)ᶜ < ε / (2 * M) := by
    have ht : Tendsto (fun R : ℕ => μ (closedBall o R)ᶜ) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := μ) (s := fun R : ℕ => (closedBall o R)ᶜ)
        (fun R => isClosed_closedBall.measurableSet.compl.nullMeasurableSet)
        (fun a b hab => compl_subset_compl.mpr (closedBall_subset_closedBall (by exact_mod_cast hab)))
        ⟨0, measure_ne_top _ _⟩
      have e : ⋂ R : ℕ, (closedBall o (R:ℝ))ᶜ = ∅ := by
        rw [← compl_iUnion, compl_empty_iff, eq_univ_iff_forall]
        intro x
        obtain ⟨R, hR⟩ := exists_nat_ge (dist x o)
        exact mem_iUnion.mpr ⟨R, mem_closedBall.mpr hR⟩
      rwa [e, measure_empty] at h
    have hp : 0 < ENNReal.ofReal (ε / (2 * M)) := ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨R, hR⟩ := ((tendsto_order.mp ht).2 _ hp).exists
    exact ⟨R, (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hR⟩
  obtain ⟨i, h1, h2, h3⟩ := member_below hu hf (isCompact_closedBall o R) (half_pos hε)
  refine ⟨i, h1, ?_⟩
  have hs : MeasurableSet (closedBall o R)ᶜ := isClosed_closedBall.measurableSet.compl
  have hi : Integrable (fun x => ε / 2 + ((closedBall o R)ᶜ).indicator (fun _ => M) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hs)
  have key : ∫ x, (f x - member u i x) ∂μ ≤
      ∫ x, (ε / 2 + ((closedBall o R)ᶜ).indicator (fun _ => M) x) ∂μ := by
    refine integral_mono ((hf.integrable μ).sub ((member_BL u i).integrable μ)) hi fun x => ?_
    by_cases hx : x ∈ closedBall o R
    · rw [indicator_of_notMem (by simpa using hx)]
      have := h2 x hx; simp only; linarith
    · rw [indicator_of_mem (show x ∈ (closedBall o R)ᶜ from hx)]
      have a := (abs_le.mp (hf.bdd x)).2
      have b := (abs_le.mp ((member_BL u i).bdd x)).1
      have c := le_abs_self B
      simp only; linarith
  rw [integral_sub (hf.integrable μ) ((member_BL u i).integrable μ), integral_add (integrable_const _)
    ((integrable_const _).indicator hs), integral_indicator_const _ hs, integral_const, probReal_univ,
    one_smul, smul_eq_mul] at key
  have : μ.real (closedBall o R)ᶜ * M ≤ ε / 2 := by
    calc _ ≤ ε / (2 * M) * M := mul_le_mul_of_nonneg_right hR.le hM0.le
      _ = ε / 2 := by field_simp
  linarith

/-- The family decides weak convergence. -/
theorem member_converge [Nonempty T] [ProperSpace T] [BorelSpace T] {u : ℕ → T} (hu : DenseRange u)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {μ : ι → ProbabilityMeasure T} {ν : ProbabilityMeasure T}
    (h : ∀ i, Tendsto (fun k => ∫ x, member u i x ∂(μ k : Measure T)) l (𝓝 (∫ x, member u i x ∂(ν : Measure T)))) :
    Tendsto μ l (𝓝 ν) := by
  have low {L B : ℝ} {f : T → ℝ} (hf : BL L B f) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ k in l, ∫ x, f x ∂(ν : Measure T) - ε < ∫ x, f x ∂(μ k : Measure T) := by
    obtain ⟨i, h1, h2⟩ := member_integral hu hf (ν : Measure T) (half_pos hε)
    filter_upwards [(tendsto_order.mp (h i)).1 (∫ x, member u i x ∂(ν : Measure T) - ε / 2) (by linarith)]
      with k hk
    have := integral_mono ((member_BL u i).integrable (μ k : Measure T)) (hf.integrable _) h1
    linarith
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨L, hL⟩
  have x₀ : T := Classical.arbitrary T
  have hf : BL (L : ℝ) (|f x₀| + C) f := by
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · have := hL.dist_le_mul x y
      rw [Real.dist_eq] at this
      linarith [le_abs_self (f x - f y)]
    · have := hC x x₀
      rw [Real.dist_eq] at this
      calc |f x| = |f x₀ + (f x - f x₀)| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [low hf hε, low hf.neg hε] with k h1 h2
  rw [integral_neg, integral_neg] at h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Projection.Law
#print axioms Projection.Law.member_below
#print axioms Projection.Law.member_integral
#print axioms Projection.Law.member_converge
