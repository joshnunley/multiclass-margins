import Pursuit.Recur
import Pursuit.Approach
/-! Properties of a limiting log integral, read off from the finite systems,
and its value at zero temperature. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

section Pure
variable {T : Type*} [PseudoMetricSpace T]

/-- Order, growth along rays, and value at zero. -/
structure Regular (P : (T → ℝ) → ℝ) : Prop where
  le : ∀ {L B L' B' c : ℝ} {F G : T → ℝ}, BL L B F → BL L' B' G → (∀ x, F x ≤ G x + c) → P F ≤ P G + c
  ray : ∀ {L B s t : ℝ} {F : T → ℝ}, BL L B F → 0 < s → s ≤ t →
    P (fun x => s * F x) ≤ s / t * P (fun x => t * F x)
  zero : P (fun _ => 0) = 0

/-- Second differences are bounded by the square of the size of the change. -/
def Curved (P : (T → ℝ) → ℝ) : Prop :=
  ∀ {L B b : ℝ} {H H₁ H₂ g : T → ℝ}, BL L B H → BL L B H₁ → BL L B H₂ → (∀ x, H₁ x = H x + g x) →
    (∀ x, H₂ x = H x - g x) → (∀ x, |g x| ≤ b) → P H₁ + P H₂ ≤ 2 * P H + b ^ 2

/-- The value at zero temperature. -/
def zeroT (P : (T → ℝ) → ℝ) (H : T → ℝ) : ℝ := limUnder atTop fun t : ℝ => P (fun x => t * H x) / t

variable {P : (T → ℝ) → ℝ} {L B : ℝ} {F G : T → ℝ}

theorem Regular.bound (h : Regular P) (hF : BL L B F) : |P F| ≤ B := by
  have h1 := h.le hF BL.zero (c := B) fun x => by have := (abs_le.mp (hF.bdd x)).2; linarith
  have h2 := h.le BL.zero hF (c := B) fun x => by have := (abs_le.mp (hF.bdd x)).1; linarith
  rw [h.zero] at h1 h2
  rw [abs_le]; constructor <;> linarith

theorem Regular.scaled_le (h : Regular P) (hF : BL L B F) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    P (fun x => s * F x) / s ≤ P (fun x => t * F x) / t := by
  have ht := hs.trans_le hst
  rw [div_le_iff₀ hs]
  refine (h.ray hF hs hst).trans (le_of_eq ?_)
  field_simp

theorem Regular.zero_tendsto (h : Regular P) (hF : BL L B F) :
    Tendsto (fun t : ℝ => P (fun x => t * F x) / t) atTop (𝓝 (zeroT P F)) := by
  have hm : Monotone fun t : ℝ => P (fun x => max t 1 * F x) / max t 1 := fun s t hst =>
    h.scaled_le hF (lt_max_of_lt_right one_pos) (max_le_max hst le_rfl)
  have hb : BddAbove (range fun t : ℝ => P (fun x => max t 1 * F x) / max t 1) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨t, rfl⟩
    have ht : (0:ℝ) < max t 1 := lt_max_of_lt_right one_pos
    have := (abs_le.mp (h.bound (hF.scale (max t 1)))).2
    rw [abs_of_pos ht] at this
    simp only
    rw [div_le_iff₀ ht]; linarith
  have h1 := (tendsto_atTop_ciSup hm hb).congr' (f₂ := fun t : ℝ => P (fun x => t * F x) / t) (by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
    rw [max_eq_left ht])
  rwa [zeroT, h1.limUnder_eq]

theorem Regular.le_zero (h : Regular P) (hF : BL L B F) {t : ℝ} (ht : 0 < t) :
    P (fun x => t * F x) / t ≤ zeroT P F :=
  ge_of_tendsto (h.zero_tendsto hF) ((eventually_ge_atTop t).mono fun _ hs => h.scaled_le hF ht hs)

theorem Regular.zero_mono (h : Regular P) {L' B' : ℝ} (hF : BL L B F) (hG : BL L' B' G) (hFG : ∀ x, F x ≤ G x) :
    zeroT P F ≤ zeroT P G := by
  refine le_of_tendsto_of_tendsto (h.zero_tendsto hF) (h.zero_tendsto hG) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  refine div_le_div_of_nonneg_right ?_ ht.le
  have := h.le (hF.scale t) (hG.scale t) (c := 0) fun x => by
    rw [add_zero]; exact mul_le_mul_of_nonneg_left (hFG x) ht.le
  linarith
end Pure

variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

section Averages
variable {n d : ℕ} (θ : Fin n → Θ) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ)

theorem avg_mul (c : ℝ) (H : Joint Θ r → ℝ) : avg (fun x => c * H x) θ X U = c * avg H θ X U := by
  rw [avg, avg, ← Finset.mul_sum]; ring

theorem avg_comb {J : Type*} [Fintype J] (h : J → ℝ) (F : J → Joint Θ r → ℝ) :
    avg (comb h F) θ X U = ∑ i, h i * avg (F i) θ X U := by
  simp only [avg, comb]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; ring

theorem avg_le [NeZero n] {F G : Joint Θ r → ℝ} {c : ℝ} (h : ∀ x, F x ≤ G x + c) :
    avg F θ X U ≤ avg G θ X U + c := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  calc avg F θ X U ≤ (n:ℝ)⁻¹ * ∑ i, (G (sample θ U X i) + c) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h _) (inv_nonneg.mpr hn.le)
    _ = _ := by rw [Finset.sum_add_distrib, avg]; simp; field_simp
end Averages

variable {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- The log integral per row. -/
def logInt (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)) (H : Joint Θ r → ℝ) (θ : ∀ k, Fin (n k) → Θ)
    (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) (k : ℕ) : ℝ := lm (n k) (σ k) (avg H (θ k) (X k))

theorem logInt_le {L B L' B' c : ℝ} {F G : Joint Θ r → ℝ} (hF : BL L B F) (hG : BL L' B' G)
    (h : ∀ x, F x ≤ G x + c) (θ : ∀ k, Fin (n k) → Θ) (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) (k : ℕ) :
    logInt σ F θ X k ≤ logInt σ G θ X k + c :=
  lm_le (Nat.cast_nonneg _) (avg_bdd hF _ _) (avg_bdd hG _ _) fun U => avg_le _ _ U h

/-- Every almost sure limit of the log integrals is regular. -/
theorem regular_of_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ} {P : (Joint Θ r → ℝ) → ℝ}
    (hP : ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → ∀ᵐ ω ∂μ,
      Tendsto (logInt σ H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (P H))) : Regular P where
  le hF hG h := by
    obtain ⟨ω, h1, h2⟩ := ((hP _ _ _ hF).and (hP _ _ _ hG)).exists
    exact le_of_tendsto_of_tendsto' h1 (h2.add_const _) fun k => logInt_le hF hG h _ _ k
  ray {L B s t F} hF hs hst := by
    have ht := hs.trans_le hst
    obtain ⟨ω, h1, h2⟩ := ((hP _ _ _ (hF.scale s)).and (hP _ _ _ (hF.scale t))).exists
    refine le_of_tendsto_of_tendsto' h1 (h2.const_mul (s / t)) fun k => ?_
    have hk : (0:ℝ) < n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n k))
    have h3 := lm_convex (σ := σ k) hk (avg_bdd (hF.scale t) (θ k ω) (X k ω)) (Bdd.const 0)
      (a := s / t) (b := 1 - s / t) (by positivity) (by rw [sub_nonneg, div_le_one ht]; exact hst) (by ring)
    rw [lm_const, mul_zero, add_zero] at h3
    refine (le_of_eq ?_).trans h3
    rw [logInt]
    congr 1
    funext U
    rw [avg_mul, avg_mul]; field_simp; ring
  zero := by
    obtain ⟨ω, h1⟩ := (hP _ _ _ BL.zero).exists
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
    have : avg (fun _ : Joint Θ r => (0:ℝ)) (θ k ω) (X k ω) = fun _ => (0:ℝ) := by funext U; simp [avg]
    rw [logInt, this, lm_const]

/-- Convergence at rational coefficients gives convergence at all real ones. -/
theorem conv_real {J : Type*} [Fintype J] {F : J → Joint Θ r → ℝ} {L B : J → ℝ} (hF : ∀ i, BL (L i) (B i) (F i))
    {P : (Joint Θ r → ℝ) → ℝ} (hreg : Regular P) {θ : ∀ k, Fin (n k) → Θ} {X : ∀ k, Fin (n k) → Fin (d k) → ℝ}
    (hq : ∀ q : J → ℚ, Tendsto (logInt σ (comb (fun i => (q i : ℝ)) F) θ X) atTop
      (𝓝 (P (comb (fun i => (q i : ℝ)) F)))) (h : J → ℝ) :
    Tendsto (logInt σ (comb h F) θ X) atTop (𝓝 (P (comb h F))) := by
  have hB (i : J) : 0 ≤ B i := (hF i).nonneg 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  set S := ∑ i, B i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hB i
  set δ := ε / (4 * (1 + S)) with hδ
  have hδ0 : 0 < δ := by positivity
  choose q hq' using fun i => exists_rat_near (h i) hδ0
  have hs : ∑ i, |h i - q i| * B i ≤ ε / 4 := by
    calc _ ≤ ∑ i, δ * B i := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hq' i).le (hB i)
      _ = δ * S := by rw [Finset.mul_sum]
      _ ≤ δ * (1 + S) := mul_le_mul_of_nonneg_left (by linarith) hδ0.le
      _ = ε / 4 := by rw [hδ]; field_simp
  have hd (x : Joint Θ r) : |comb h F x - comb (fun i => (q i : ℝ)) F x| ≤ ε / 4 := by
    have := (comb_BL hF (h - fun i => (q i : ℝ))).bdd x
    rw [comb_sub] at this
    exact this.trans hs
  have b1 := comb_BL hF h
  have b2 := comb_BL hF fun i => (q i : ℝ)
  have u1 (x) : comb h F x ≤ comb (fun i => (q i : ℝ)) F x + ε / 4 := by
    have := (abs_le.mp (hd x)).2; linarith
  have u2 (x) : comb (fun i => (q i : ℝ)) F x ≤ comb h F x + ε / 4 := by
    have := (abs_le.mp (hd x)).1; linarith
  have p1 := hreg.le b1 b2 u1
  have p2 := hreg.le b2 b1 u2
  filter_upwards [Metric.tendsto_nhds.mp (hq q) (ε / 4) (by linarith)] with k hk
  have l1 := logInt_le (σ := σ) b1 b2 u1 θ X k
  have l2 := logInt_le (σ := σ) b2 b1 u2 θ X k
  rw [Real.dist_eq, abs_lt] at hk ⊢
  constructor <;> linarith [hk.1, hk.2]

end Projection.Law
#print axioms Projection.Law.regular_of_limit
#print axioms Projection.Law.conv_real
