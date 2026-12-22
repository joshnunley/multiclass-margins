import Pursuit.SceneSeries
/-! **Systems on finer and finer trees, with sizes to be chosen.** For a good choice of the sizes the
derivative of the pressure has a limit bound at almost every angle. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation Projection.Pressure

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J) [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

theorem chord_meas (E : Finset (Fin M)) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => S.chord E p.1 (p.2 0) (p.2 1) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have snd' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => fun i => (p.2 i).2 := measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).snd
  have mR (α β : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => ((fr (p.2 0).2)ᵀ * fr (p.2 1).2) α β := (two_lap α β).comp snd'
  unfold chord
  refine (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => ?_).sub (Measurable.const_mul ?_ _)
  · exact ((S.two_slope E i α 0).mul ((mR α β).sub (S.two_dist fun d => trail S.P.B d α β))).mul (S.two_slope E i β 1)
  · simp only [trace, diag_apply, mul_apply (M := trail _ _)]
    exact Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (S.two_dist (fun d => trail S.P.A d α β)).mul (mR β α)

theorem chord_le (E : Finset (Fin M)) {K : ℝ} (hK : ∀ d ≤ k, ‖trail S.P.A d‖ ≤ K) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' : S.c.J × St N r) :
    |S.chord E ω z z'| ≤ E.card * (Fintype.card r * (Fintype.card r * (S.h.L * 2 * S.h.L))) + N * (Fintype.card r * K) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have L0 := S.h.L0
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _))
  have bR (α β : r) : |((fr z.2)ᵀ * fr z'.2) α β| ≤ 1 := (entry_le _ α β).trans (overlap_norm (fr_unit _) (fr_unit _))
  unfold chord
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => (?_ : _ ≤ S.h.L * 2 * S.h.L)))).trans (le_of_eq ?_))
    · rw [abs_mul, abs_mul]
      refine mul_le_mul (mul_le_mul (S.h.f1_le _ _ _) ?_ (abs_nonneg _) L0) (S.h.f1_le _ _ _) (abs_nonneg _) (by positivity)
      exact (abs_sub _ _).trans ((add_le_add (bR α β) (trail_entry S.P.full _ α β)).trans (by norm_num))
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    refine mul_le_mul_of_nonneg_left ((trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)
    exact (mul_le_mul (hK _ (Stir.top_le S.c z.1 z'.1)) (overlap_norm (fr_unit _) (fr_unit _)) (norm_nonneg _) K0).trans (mul_one _).le

theorem av_bound (E : Finset (Fin M)) (n : ℕ) {Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ} (m : Measurable (Function.uncurry Φ)) {K : ℝ} (hK : ∀ ω z, |Φ ω z| ≤ K) : |S.av E n Φ| ≤ K := by
  obtain ⟨Q, hQ, j⟩ := S.joint E n
  rw [j Φ m ⟨K, hK⟩]
  have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun p => Φ p.1 p.2) (C := K) (Eventually.of_forall fun p => hK _ _)
  rwa [probReal_univ, mul_one] at this
end Scene

/-- The law of the angle. -/
def angles : Measure ℝ := ProbabilityTheory.cond volume (Ioc 0 (Real.pi / 2))

instance : IsProbabilityMeasure angles := ProbabilityTheory.cond_isProbabilityMeasure_of_finite (by
  rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr (by positivity)).ne') (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

theorem angles_ae {p : ℝ → Prop} (h : ∀ᵐ x ∂angles, p x) : ∀ᵐ x ∂volume.restrict (Ioc 0 (Real.pi / 2)), p x := by
  rw [angles, ProbabilityTheory.cond] at h
  exact (Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).mp h

/-- **Data for a sequence of systems on finer and finer trees.** -/
structure Plan (r : Type) [Fintype r] [DecidableEq r] (X Y : Type) [Fintype X] [MeasurableSpace Y] where
  k : ℕ → ℕ
  s : ∀ n, Fin (k n) → ℝ
  h0 : ∀ n i, 0 < s n i
  h1 : ∀ n i, s n i < 1
  hm : ∀ n, StrictMono (s n)
  near : Refine fun n => round (s n)
  P : ∀ n, Rig r (k n)
  z : Sizes
  E : ∀ N, Finset (Fin (z.M N))
  α : ℝ
  rate : Tendsto (fun N => ((E N).card : ℝ) / z.d N) atTop (𝓝 α)
  h : Pot Y r
  ν : Measure Y
  [pν : IsProbabilityMeasure ν]
  σ : ∀ N, Measure (St (z.d N) r)
  [pσ : ∀ N, IsProbabilityMeasure (σ N)]
  β : ℝ → Mat r
  a : ℝ → Mat r
  β_path : Path β
  β_mono : Monotone β
  β_right : Right β
  β_pos : ∀ x, 0 ≤ β x
  β_cap : ∀ x, β x ≤ 1
  a_path : Path a
  a_mono : Monotone a
  a_right : Right a
  a_pos : ∀ x, 0 ≤ a x
  K : ℝ
  a_le : ∀ x, ‖a x‖ ≤ K
  hB : ∀ n, ∀ d ≤ k n, trail (P n).B d = onto (s n) β d
  hA : ∀ n, ∀ d ≤ k n, trail (P n).A d = a (code (s n) d)

attribute [instance] Plan.pν Plan.pσ

namespace Plan
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : Plan r X Y)

/-- The systems on one tree. -/
def series (n : ℕ) : Series r (T.s n) ℝ := (T.P n).series X (T.h0 n) (T.h1 n) (T.hm n) T.h T.ν T.z T.E T.σ

/-- One system. -/
def scene (n N : ℕ) (w : ℝ × (ℕ → ℝ)) : Scene r (T.s n) (T.z.M N) (T.z.d N) X Y (Fin (N + 1)) := (T.P n).scene X (T.h0 n) (T.h1 n) (T.hm n) T.h T.ν T.z T.σ N w

/-- The systems at chosen sizes. -/
def march {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) (θ : ℝ) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) : March r X Y where
  k := T.k
  s := T.s
  h1 := T.h1
  near := T.near
  M n := T.z.M (pick n)
  D n := T.z.d (pick n)
  D_pos n := T.z.d_pos _
  grow := T.z.grow.comp hp
  J n := pick n + 1
  S n := T.scene n (pick n) (θ, x)
  E n := T.E (pick n)
  α := T.α
  rate := T.rate.comp hp
  θ := θ
  angle _ := rfl
  h := T.h
  pot _ := rfl
  calm := by
    have t := (T.z.g_small.comp hp).const_mul 8
    rw [mul_zero] at t
    refine squeeze_zero (fun n => div_nonneg (T.scene n (pick n) (θ, x)).wave_nonneg (Nat.cast_nonneg _)) (fun n => ?_) t
    have := (T.P n).scene_wave X (T.h0 n) (T.h1 n) (T.hm n) T.h T.ν T.z T.σ (pick n) (w := (θ, x)) hx
    refine (div_le_div_of_nonneg_right this (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    simp only [Function.comp_apply]; ring
  β := T.β
  a := T.a
  β_path := T.β_path
  β_mono := T.β_mono
  β_right := T.β_right
  β_pos := T.β_pos
  β_cap := T.β_cap
  a_path := T.a_path
  a_mono := T.a_mono
  a_right := T.a_right
  a_pos := T.a_pos
  K := T.K
  a_le := T.a_le
  hB := T.hB
  hA := T.hA

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- **Good amplitudes exist.** For them all defects tend to zero at almost every angle. -/
theorem good {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) (τ : Measure ℝ) [IsProbabilityMeasure τ] (fit : ∀ n, (T.series n).Fit τ n (pick n)) :
    ∃ (x : ℕ → ℝ) (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2), ∀ᵐ θ ∂τ, ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ),
      Tendsto (fun j => defect ((T.march hp θ hx).law j : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0) := by
  have a := fits τ T.series fit
  have b : ∀ᵐ w ∂amps.prod τ, (∀ i, w.1 i ∈ Ioc (1:ℝ) 2) ∧ ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ),
      Tendsto (fun j => defect ((T.series j).law (pick j) w.swap : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0) := by
    have := (Measure.measurePreserving_swap (μ := amps) (ν := τ)).quasiMeasurePreserving.ae a
    exact this
  obtain ⟨x, h⟩ := (Measure.ae_ae_of_ae_prod b).exists
  obtain ⟨θ₀, h'⟩ := h.exists
  exact ⟨x, h'.1, h.mono fun θ q => q.2⟩
end Plan

namespace March
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : March r X Y)
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- **The bound for the derivative along the whole sequence.** -/
theorem pull_low (H : ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ), Tendsto (fun j => defect (T.law j : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0))
    (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (hα : 0 ≤ T.α) (hθ : 0 < Real.sin T.θ ^ 2) {L : Mat r} (y : Direct.Pair T.a T.β L) :
    Tendsto (fun n => max 0 (-bil T.a T.β - T.pull n)) atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨φ, h1, h2⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, μ, q, p, C, Z⟩ := (T.sub h2).settle fun l n i f => (H l n i f).comp h2.tendsto_atTop
  obtain ⟨v, t1, t2⟩ := Z.pull_limit t (fun n => inv _) hα hθ y
  refine ⟨φ ∘ ψ, ?_⟩
  have t3 : Tendsto (fun n => max 0 (-bil T.a T.β - T.pull (ns (φ (ψ n))))) atTop (𝓝 (max 0 (-bil T.a T.β - v))) := tendsto_const_nhds.max (tendsto_const_nhds.sub t1)
  rwa [max_eq_left (show -bil T.a T.β - v ≤ 0 from sub_nonpos.mpr t2)] at t3
end March

namespace Plan
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : Plan r X Y)
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- The derivative is bounded. -/
theorem pull_bound {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) : ∃ C, ∀ n θ, |(T.march hp θ hx).pull n| ≤ C := by
  obtain ⟨R, hR⟩ := T.rate.bddAbove_range
  have hR' (N : ℕ) : ((T.E N).card : ℝ) / T.z.d N ≤ R := hR ⟨N, rfl⟩
  have L0 := T.h.L0
  refine ⟨R * (Fintype.card r * (Fintype.card r * (T.h.L * 2 * T.h.L))) + Fintype.card r * T.K, fun n θ => ?_⟩
  have N0 := T.z.d_real (pick n)
  have a := (T.scene n (pick n) (θ, x)).av_bound (T.E (pick n)) 2 (Φ := fun ω z => (T.scene n (pick n) (θ, x)).chord (T.E (pick n)) ω (z 0) (z 1)) ((T.scene n (pick n) (θ, x)).chord_meas _) fun ω z =>
    (T.scene n (pick n) (θ, x)).chord_le (T.E (pick n)) (K := T.K) (fun d hd => (congrArg norm (T.hA n d hd)).le.trans (T.a_le _)) ω (z 0) (z 1)
  change |_ / (T.z.d (pick n) : ℝ)| ≤ _
  rw [abs_div, abs_of_pos N0, div_le_iff₀ N0]
  refine a.trans ?_
  have c : 0 ≤ (Fintype.card r : ℝ) * (Fintype.card r * (T.h.L * 2 * T.h.L)) := by positivity
  have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ N0).mp (hR' (pick n))) c
  change ((T.E (pick n)).card : ℝ) * (Fintype.card r * (Fintype.card r * (T.h.L * 2 * T.h.L))) + T.z.d (pick n) * (Fintype.card r * T.K) ≤ _
  linarith

/-- **The change between the two ends** along a good choice of sizes. -/
theorem change_le {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) (fit : ∀ n, (T.series n).Fit angles n (pick n)) (t : Sharp T.h) (inv : ∀ N, Rotation.Invariant ((T.σ N).map fr)) (hα : 0 ≤ T.α)
    {L : Mat r} (y : Direct.Pair T.a T.β L) {v : ℝ} (hv : ∀ᶠ n in atTop, (T.P n).vol = v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((T.series n).ground (pick n) (Real.pi / 2) - (T.series n).ground (pick n) 0) / T.z.d (pick n) ≤ bil T.a T.β / 2 - v / 2 + ε := by
  obtain ⟨x, hx, good⟩ := T.good hp angles fit
  obtain ⟨C, hC⟩ := T.pull_bound hp hx
  have pi0 : (0:ℝ) ≤ Real.pi / 2 := by positivity
  let u : ℕ → ℝ → ℝ := fun n θ => (T.march hp θ hx).pull n
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have Iu (n : ℕ) : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ * u n θ) volume 0 (Real.pi / 2) := by
    have a := ((T.scene n (pick n) (0, x)).slope (T.E (pick n))).1.div_const (T.z.d (pick n) : ℝ)
    refine a.congr fun θ _ => ?_
    exact mul_div_assoc _ _ _
  have It : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ * (-bil T.a T.β)) volume 0 (Real.pi / 2) := ((Real.continuous_sin.mul Real.continuous_cos).mul continuous_const).intervalIntegrable _ _
  let F : ℕ → ℝ → ℝ := fun n θ => max 0 (Real.sin θ * Real.cos θ * (-bil T.a T.β) - Real.sin θ * Real.cos θ * u n θ)
  have sc (θ : ℝ) : |Real.sin θ * Real.cos θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one _) (abs_nonneg _) (Real.abs_cos_le_one _)
  have bF (n θ) : |F n θ| ≤ |bil T.a T.β| + C := by
    have a : |Real.sin θ * Real.cos θ * (-bil T.a T.β) - Real.sin θ * Real.cos θ * u n θ| ≤ |bil T.a T.β| + C := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (sc θ)
      · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (sc θ)).trans (hC n θ)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le ((abs_nonneg _).trans a) ((le_abs_self _).trans a)
  have mF (n) : AEStronglyMeasurable (F n) (volume.restrict (uIoc 0 (Real.pi / 2))) :=
    aestronglyMeasurable_const.sup (It.aestronglyMeasurable_restrict_uIoc.sub (Iu n).aestronglyMeasurable_restrict_uIoc)
  have IF (n) : IntervalIntegrable (F n) volume 0 (Real.pi / 2) := by
    rw [intervalIntegrable_iff]
    have : IsFiniteMeasure (volume.restrict (uIoc 0 (Real.pi / 2))) := ⟨by rw [Measure.restrict_apply_univ, uIoc_of_le pi0, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    exact Integrable.of_bound (mF n) (|bil T.a T.β| + C) (Eventually.of_forall (bF n))
  have lim : Tendsto (fun n => ∫ θ in (0:ℝ)..Real.pi / 2, F n θ) atTop (𝓝 (∫ θ in (0:ℝ)..Real.pi / 2, (fun _ => (0:ℝ)) θ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => |bil T.a T.β| + C) (Eventually.of_forall mF) (Eventually.of_forall fun n => Eventually.of_forall fun θ _ => bF n θ) intervalIntegrable_const ?_
    rw [uIoc_of_le pi0]
    refine (ae_restrict_iff' measurableSet_Ioc).mp ?_
    filter_upwards [angles_ae good, ae_restrict_mem measurableSet_Ioc] with θ g hθ
    have s0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have c0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
    have w := (T.march hp θ hx).pull_low g t (fun n => inv _) hα (pow_pos s0 2) y
    have w' := w.const_mul (Real.sin θ * Real.cos θ)
    rw [mul_zero] at w'
    refine w'.congr fun n => ?_
    rw [mul_max_of_nonneg _ _ (mul_nonneg s0.le c0), mul_zero, mul_sub]
    rfl
  rw [intervalIntegral.integral_zero] at lim
  have g := (T.z.g_small.comp hp).const_mul 32
  rw [mul_zero] at g
  have e1 := g.eventually (gt_mem_nhds (half_pos hε))
  have e2 := lim.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [e1, e2, hv] with n h1 h2 h3
  have N0 := T.z.d_real (pick n)
  have a := (T.P n).scene_change X (T.h0 n) (T.h1 n) (T.hm n) T.h T.ν T.z T.E T.σ (pick n) hx
  have eq : ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * (T.scene n (pick n) (θ, x)).av (T.E (pick n)) 2 (fun ω q => (T.scene n (pick n) (θ, x)).chord (T.E (pick n)) ω (q 0) (q 1)) =
      T.z.d (pick n) * ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * u n θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    change _ = (T.z.d (pick n) : ℝ) * (Real.sin θ * Real.cos θ * (_ / (T.z.d (pick n) : ℝ)))
    field_simp
    rfl
  have a' : (T.series n).ground (pick n) (Real.pi / 2) + T.z.d (pick n) * (T.P n).vol / 2 ≤ (T.series n).ground (pick n) 0 + 32 * T.z.g (pick n) - T.z.d (pick n) * ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * u n θ := by
    rw [← eq]; exact a
  have b : -(bil T.a T.β / 2) - ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * u n θ ≤ ∫ θ in (0:ℝ)..Real.pi / 2, F n θ := by
    have half : ∫ θ in (0:ℝ)..Real.pi / 2, Real.sin θ * Real.cos θ * (-bil T.a T.β) = -(bil T.a T.β / 2) := by
      rw [intervalIntegral.integral_mul_const, integral_sin_mul_cos₁, Real.sin_pi_div_two, Real.sin_zero]; ring
    rw [← half, ← intervalIntegral.integral_sub It (Iu n)]
    exact intervalIntegral.integral_mono_on pi0 (It.sub (Iu n)) (IF n) fun θ _ => le_max_right _ _
  rw [div_le_iff₀ N0]
  rw [h3] at a'
  have h1' : 32 * T.z.g (pick n) < ε / 2 * T.z.d (pick n) := by
    have q : 32 * (T.z.g (pick n) / T.z.d (pick n)) < ε / 2 := h1
    rw [← mul_div_assoc, div_lt_iff₀ N0] at q
    exact q
  have b' := mul_le_mul_of_nonneg_left (b.trans h2.le) N0.le
  nlinarith
end Plan
end Projection.Gibbs
#print axioms Projection.Gibbs.Plan.good
#print axioms Projection.Gibbs.March.pull_low
#print axioms Projection.Gibbs.Plan.change_le
