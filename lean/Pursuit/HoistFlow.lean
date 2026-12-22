import Pursuit.Hoist
import Pursuit.BandFlow
import Pursuit.Swap
/-! **The rate of change is small.** The bounds for a system of rows are applied at every angle. The
averages at an angle are controlled by those at the start, since the rate is bounded. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk Projection.Observation

namespace Swing
variable {ι : Type} [Fintype ι] {k : ℕ} {Y : Type} [MeasurableSpace Y] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (R : Swing ι k Y U κ)
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure Y} [IsProbabilityMeasure σ] {ρ : Measure U} [IsProbabilityMeasure ρ]

/-- **Averages of nonnegative functions change by a bounded factor.** -/
theorem mean_grow {a b : ℝ} (ha : ∀ θ ω z, |R.solo c θ ω z| ≤ a) (hb : ∀ θ ω z z', |R.duet c θ ω z z'| ≤ b) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    {n : ℕ} {Ψ : (Fin n → c.J × U) → ℝ} (Ψm : Measurable Ψ) {C : ℝ} (hC : ∀ s, |Ψ s| ≤ C) (h0 : ∀ s, 0 ≤ Ψ s) (θ₁ θ₂ : ℝ) :
    R.mean c ρ σ θ₂ n (fun _ s => Ψ s) ≤ Real.exp (2 * n * (a + (2 * n + 3) * b) * |θ₂ - θ₁|) * R.mean c ρ σ θ₁ n fun _ s => Ψ s := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := Rung.base_ne c (ρ := ρ)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have nS : Nonempty (c.J × U) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne (c.base ρ) (Measure.eq_zero_of_isEmpty _)
  set B := R.blend c hW ρ with hB
  have pr (θ ω z z') : |B.pair θ ω z z'| ≤ b := by rw [hB, R.blend_pair c hW]; exact hb _ _ _ _
  have sf (θ ω z) : |B.self θ ω z| ≤ a + b := by
    have e : B.self θ ω z = R.solo c θ ω z - R.duet c θ ω z z := by rw [← R.blend_self c hW (ρ := ρ), R.blend_pair c hW, add_sub_cancel_right]
    rw [e]; exact (abs_sub _ _).trans (add_le_add (ha _ _ _) (hb _ _ _ _))
  have nx (θ ω z) : |B.next θ ω z| ≤ b := by
    have h := norm_integral_le_of_norm_le_const (μ := (B.at' θ).gibbs ω) (f := fun z' => B.pair θ ω z z') (Eventually.of_forall fun z' => pr θ ω z z')
    refine h.trans ((mul_le_mul_of_nonneg_left ?_ b0).trans (mul_one b).le)
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
  have p (m : ℕ) (hm : m ≤ n + 1) (θ ω) (s : Fin m → c.J × U) (l : Fin m) : |B.push θ ω s l| ≤ a + (2 * n + 3) * b := by
    have m1 : (m:ℝ) ≤ n + 1 := by exact_mod_cast hm
    have s1 : |∑ l', B.pair θ ω (s l) (s l')| ≤ m * b := (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l' _ => pr θ ω _ _).trans (le_of_eq (by simp)))
    have s2 : |(m:ℝ) * B.next θ ω (s l)| ≤ m * b := by rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (nx _ _ _) (Nat.cast_nonneg _)
    have s3 : (m:ℝ) * b ≤ (n + 1) * b := mul_le_mul_of_nonneg_right m1 b0
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (sf _ _ _) s1)) s2).trans ?_)
    linarith
  have g := B.level_grow Ψm hC h0 (K := a + (2 * n + 3) * b) (by positivity) (fun θ ω s l => p n (Nat.le_succ n) θ ω s l) (fun θ ω s l => p (n + 1) le_rfl θ ω s l) θ₁ θ₂
  have e (θ) : B.level Ψ θ = R.mean c ρ σ θ n fun _ s => Ψ s := R.blend_av c hW θ n _
  rwa [e, e] at g
end Swing

namespace Hoist
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M : ℕ} {n₁ n₀ Z₁ Z₀ : Type} [Fintype n₁] [Fintype n₀] [Fintype Z₁] [Fintype Z₀]
  {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T] (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T)

/-- The overlap of the second frames. -/
def lapse (t t' : T) : Mat r := (S.U t)ᵀ * S.U t'

theorem lapse_meas (α β : r) : Measurable fun q : T × T => S.lapse q.1 q.2 α β := by
  simp only [lapse, mul_apply, transpose_apply]
  exact Finset.measurable_fun_sum _ fun x _ => ((S.U_meas x α).comp measurable_fst).mul ((S.U_meas x β).comp measurable_snd)

theorem shift_meas (α β : r) : Measurable fun q : T × T => S.shift q.1 q.2 α β := by
  simp only [shift, Matrix.sub_apply, mul_apply, transpose_apply]
  exact (Finset.measurable_fun_sum _ fun x _ => ((S.V_meas x α).comp measurable_fst).mul ((S.V_meas x β).comp measurable_snd)).sub
    (Finset.measurable_fun_sum _ fun x _ => ((S.U_meas x α).comp measurable_fst).mul ((S.U_meas x β).comp measurable_snd))

theorem lapse_le (t t' : T) (α β : r) : |S.lapse t t' α β| ≤ 1 := cross_entry (S.U_unit t) (S.U_unit t') α β

/-- A bound for the first order term. -/
def girth : ℝ := S.R ^ 2 * (1 + Fintype.card r)

theorem girth_nonneg : 0 ≤ S.girth := mul_nonneg (sq_nonneg _) (by positivity)

theorem mix_lapse (θ : ℝ) (t t' : T) : (S.mix θ t)ᵀ * S.mix θ t' = S.lapse t t' + Real.sin θ ^ 2 • S.shift t t' := by
  rw [mix_mul, lapse, shift, Real.cos_sq', sub_smul, one_smul, smul_sub]
  abel

theorem joint [MeasurableSpace r] [MeasurableSingletonClass r] (θ : ℝ) (E : Finset (Fin M)) (n : ℕ) : ∃ Q : Measure ((((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin n → S.c.J × T)), IsProbabilityMeasure Q ∧
    ∀ Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) → (Fin n → S.c.J × T) → ℝ, Measurable (Function.uncurry Φ) → (∃ K, ∀ ω z, |Φ ω z| ≤ K) → (S.band θ).av E n Φ = ∫ p, Φ p.1 p.2 ∂Q := (S.band θ).joint E n

/-- The distance of the overlap at an angle from a path. -/
def off (θ : ℝ) (C : Fin (k + 1) → Mat r) (x x' : S.c.J × T) : ℝ := (S.band θ).off C x x'

theorem off_nonneg (θ : ℝ) (C : Fin (k + 1) → Mat r) (x x' : S.c.J × T) : 0 ≤ S.off θ C x x' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem off_meas (θ : ℝ) (C : Fin (k + 1) → Mat r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => S.off θ C (p.2 0) (p.2 1) := by
  refine Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => Measurable.abs (((S.band θ).dep_meas fun d => trail C d α β).sub ?_)
  simp only [mul_apply, transpose_apply]
  exact Finset.measurable_fun_sum _ fun x _ => (((S.band θ).F_meas x α).comp ((S.band θ).state_at 0)).mul (((S.band θ).F_meas x β).comp ((S.band θ).state_at 1))

/-- Close functions have close averages. -/
theorem av_near [MeasurableSpace r] [MeasurableSingletonClass r] (θ : ℝ) (E : Finset (Fin M)) (n : ℕ) {Φ Φ' : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) → (Fin n → S.c.J × T) → ℝ} (m : Measurable (Function.uncurry Φ)) (m' : Measurable (Function.uncurry Φ'))
    {K : ℝ} (hK : ∀ ω z, |Φ ω z| ≤ K) {ε : ℝ} (h : ∀ ω z, |Φ ω z - Φ' ω z| ≤ ε) : |(S.band θ).av E n Φ - (S.band θ).av E n Φ'| ≤ ε := by
  obtain ⟨Q, pQ, a⟩ := S.joint θ E n
  have b' (ω z) : |Φ' ω z| ≤ K + ε := by
    have := abs_sub_abs_le_abs_sub (Φ' ω z) (Φ ω z)
    rw [abs_sub_comm] at this
    linarith [hK ω z, h ω z]
  have i1 : Integrable (fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin n → S.c.J × T) => Φ p.1 p.2) Q := Integrable.of_bound m.aestronglyMeasurable K (Eventually.of_forall fun p => hK p.1 p.2)
  have i2 : Integrable (fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin n → S.c.J × T) => Φ' p.1 p.2) Q := Integrable.of_bound m'.aestronglyMeasurable (K + ε) (Eventually.of_forall fun p => b' p.1 p.2)
  rw [a Φ m ⟨K, hK⟩, a Φ' m' ⟨_, b'⟩, ← integral_sub i1 i2]
  have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun p => Φ p.1 p.2 - Φ' p.1 p.2) (Eventually.of_forall fun p => h p.1 p.2)
  rwa [probReal_univ, mul_one] at this

/-- The errors of an exchange. -/
structure Near (N η ε b : ℝ) : Prop where
  N0 : 0 < N
  near : ∀ t t' α β, |N * S.shift t t' α β - firstOf (S.z t) (S.z t') (S.lapse t t') α β| ≤ η
  drag : ∀ d t t', |S.drag d t t'| ≤ ε
  path : ∀ d ≤ k, ∀ α β, |trail S.A d α β| ≤ b

variable {S} {N η ε b : ℝ} (H : S.Near N η ε b)

include H

theorem Near.shift_le (t t' : T) (α β : r) : |S.shift t t' α β| ≤ (S.girth + η) / N := by
  rw [le_div_iff₀ H.N0]
  have q := (abs_sub_abs_le_abs_sub (N * S.shift t t' α β) _).trans (H.near t t' α β)
  rw [abs_mul, abs_of_pos H.N0] at q
  have f := firstOf_le (S.z_le t) (S.z_le t') (S.lapse_le t t') α β
  rw [girth]; linarith

theorem Near.size (θ : ℝ) (t t' : T) : size1 (Real.sin θ ^ 2 • S.shift t t') ≤ Fintype.card r * (Fintype.card r * ((S.girth + η) / N)) := size1_le fun α β => by
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_sq_le_one θ)).trans (H.shift_le t t' α β)

theorem Near.off_back (θ : ℝ) (C : Fin (k + 1) → Mat r) (x x' : S.c.J × T) : size1 (trail C (S.c.dist x.1 x'.1) - S.lapse x.2 x'.2) ≤ S.off θ C x x' + Fintype.card r * (Fintype.card r * ((S.girth + η) / N)) := by
  have e : trail C (S.c.dist x.1 x'.1) - S.lapse x.2 x'.2 = (trail C (S.c.dist x.1 x'.1) - (S.mix θ x.2)ᵀ * S.mix θ x'.2) + Real.sin θ ^ 2 • S.shift x.2 x'.2 := by rw [S.mix_lapse]; abel
  rw [e]
  exact (size1_add _ _).trans (add_le_add le_rfl (H.size θ _ _))

theorem Near.off_on (θ : ℝ) (C : Fin (k + 1) → Mat r) (x x' : S.c.J × T) : S.off θ C x x' ≤ size1 (trail C (S.c.dist x.1 x'.1) - S.lapse x.2 x'.2) + Fintype.card r * (Fintype.card r * ((S.girth + η) / N)) := by
  have e : trail C (S.c.dist x.1 x'.1) - (S.mix θ x.2)ᵀ * S.mix θ x'.2 = (trail C (S.c.dist x.1 x'.1) - S.lapse x.2 x'.2) + -(Real.sin θ ^ 2 • S.shift x.2 x'.2) := by rw [S.mix_lapse]; abel
  change size1 (trail C (S.c.dist x.1 x'.1) - (S.mix θ x.2)ᵀ * S.mix θ x'.2) ≤ _
  rw [e]
  refine (size1_add _ _).trans (add_le_add le_rfl ?_)
  have n : size1 (-(Real.sin θ ^ 2 • S.shift x.2 x'.2)) = size1 (Real.sin θ ^ 2 • S.shift x.2 x'.2) := by simp only [size1, Matrix.neg_apply, abs_neg]
  rw [n]; exact H.size θ _ _

/-- A bound for the terms of one state. -/
def lone (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) (ε : ℝ) : ℝ := S.R ^ 2 * size1 (S.Q - trail S.A k) + ε

/-- A bound for the terms of two states. -/
def pairs (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) (q η ε b : ℝ) : ℝ := q * (Fintype.card r * (Fintype.card r * (S.h.L * (S.girth + η) * S.h.L))) + (ε + S.R ^ 2 * (Fintype.card r * (Fintype.card r * b)))

variable [MeasurableSpace r] [MeasurableSingletonClass r]

theorem Near.cross_le (E : Finset (Fin M)) (θ : ℝ) (ω) (x x' : S.c.J × T) : |S.cross θ E ω x x'| ≤ E.card / N * (Fintype.card r * (Fintype.card r * (S.h.L * (S.girth + η) * S.h.L))) := by
  have h := (S.band θ).rows_le E (P := S.shift) H.shift_le ω x x'
  refine h.trans (le_of_eq ?_)
  change (E.card : ℝ) * (Fintype.card r * (Fintype.card r * (S.h.L * ((S.girth + η) / N) * S.h.L))) = _
  ring

theorem Near.solo_le (E : Finset (Fin M)) (θ : ℝ) (ω) (x : S.c.J × T) : |(S.swing E).solo S.c θ ω x| ≤ S.lone ε := by
  rw [S.swing_solo]
  exact (abs_add_le _ _).trans (add_le_add (bilin_le (S.z_le _) (S.z_le _) _) (H.drag _ _ _))

theorem Near.duet_le (E : Finset (Fin M)) (θ : ℝ) (ω) (x x' : S.c.J × T) : |(S.swing E).duet S.c θ ω x x'| ≤ S.pairs (E.card / N) η ε b := by
  rw [S.swing_duet]
  refine (abs_add_le _ _).trans (add_le_add (H.cross_le E θ ω x x') ((abs_sub _ _).trans (add_le_add (H.drag _ _ _) ?_)))
  refine (bilin_le (S.z_le _) (S.z_le _) _).trans (mul_le_mul_of_nonneg_left (size1_le (H.path _ ?_)) (sq_nonneg _))
  exact Color.Schedule.height S.c.shape _ _

/-- The factor for the averages. -/
def boost (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) (q η ε b : ℝ) : ℝ := Real.exp (2 * (2:ℕ) * (S.lone ε + (2 * (2:ℕ) + 3) * S.pairs q η ε b) * (Real.pi / 2))

/-- The error of the overlaps. -/
def slip (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) (N η : ℝ) : ℝ := Fintype.card r * (Fintype.card r * ((S.girth + η) / N))

/-- **The error at an angle is controlled by the error at the start.** -/
theorem Near.dev_le {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (E : Finset (Fin M)) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    (S.band θ).dev E C ≤ S.boost (E.card / N) η ε b * ((S.band 0).dev E C + S.slip N η) + S.slip N η := by
  obtain ⟨t₀⟩ := S.ρ.nonempty_of_neZero
  let Ψ : (Fin 2 → S.c.J × T) → ℝ := fun x => size1 (trail C (S.c.dist (x 0).1 (x 1).1) - S.lapse (x 0).2 (x 1).2)
  have mΨ : Measurable Ψ := by
    refine Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => Measurable.abs (Measurable.sub ?_ ?_)
    · have a (b : Fin 2) : Measurable fun x : Fin 2 → S.c.J × T => (x b).1 := (measurable_pi_apply b).fst
      exact (measurable_of_countable fun q : S.c.J × S.c.J => trail C (S.c.dist q.1 q.2) α β).comp ((a 0).prodMk (a 1))
    · have a (b : Fin 2) : Measurable fun x : Fin 2 → S.c.J × T => (x b).2 := (measurable_pi_apply b).snd
      exact (S.lapse_meas α β).comp ((a 0).prodMk (a 1))
  have bΨ (x) : |Ψ x| ≤ Fintype.card r * (Fintype.card r * 2) := by
    rw [abs_of_nonneg (size1_nonneg _)]
    exact size1_le fun α β => (abs_sub _ _).trans ((add_le_add (Scene.trail_entry hC _ α β) (S.lapse_le _ _ α β)).trans (by norm_num))
  obtain ⟨Q0, pQ0, a0⟩ := S.joint 0 E 2
  obtain ⟨Q1, pQ1, a1⟩ := S.joint θ E 2
  have mΨ' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => Ψ p.2 := mΨ.comp measurable_snd
  have bO (θ : ℝ) (x : Fin 2 → S.c.J × T) : |S.off θ C (x 0) (x 1)| ≤ Fintype.card r * (Fintype.card r * 2) + S.slip N η := by
    rw [abs_of_nonneg (S.off_nonneg _ _ _ _)]
    exact (H.off_on θ C _ _).trans (add_le_add ((le_abs_self _).trans (bΨ x)) le_rfl)
  have e1 : (S.band θ).dev E C = ∫ p, S.off θ C (p.2 0) (p.2 1) ∂Q1 := a1 (fun _ x => S.off θ C (x 0) (x 1)) (S.off_meas θ C) ⟨_, fun _ x => bO θ x⟩
  have e0 : (S.band 0).dev E C = ∫ p, S.off 0 C (p.2 0) (p.2 1) ∂Q0 := a0 (fun _ x => S.off 0 C (x 0) (x 1)) (S.off_meas 0 C) ⟨_, fun _ x => bO 0 x⟩
  have f1 : (S.band θ).av E 2 (fun _ x => Ψ x) = ∫ p, Ψ p.2 ∂Q1 := a1 (fun _ x => Ψ x) mΨ' ⟨_, fun _ x => bΨ x⟩
  have f0 : (S.band 0).av E 2 (fun _ x => Ψ x) = ∫ p, Ψ p.2 ∂Q0 := a0 (fun _ x => Ψ x) mΨ' ⟨_, fun _ x => bΨ x⟩
  have iO (θ : ℝ) (Q : Measure ((((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T))) [IsProbabilityMeasure Q] : Integrable (fun p => S.off θ C (p.2 0) (p.2 1)) Q :=
    Integrable.of_bound (S.off_meas θ C).aestronglyMeasurable _ (Eventually.of_forall fun p => bO θ p.2)
  have iΨ (Q : Measure ((((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T))) [IsProbabilityMeasure Q] : Integrable (fun p => Ψ p.2) Q :=
    Integrable.of_bound mΨ'.aestronglyMeasurable _ (Eventually.of_forall fun p => bΨ p.2)
  have c1 : (S.band θ).dev E C ≤ (S.band θ).av E 2 (fun _ x => Ψ x) + S.slip N η := by
    rw [e1, f1]
    refine (integral_mono (iO θ Q1) ((iΨ Q1).add (integrable_const _)) fun p => H.off_on θ C _ _).trans (le_of_eq ?_)
    rw [integral_add' (iΨ Q1) (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  have c0 : (S.band 0).av E 2 (fun _ x => Ψ x) ≤ (S.band 0).dev E C + S.slip N η := by
    rw [e0, f0]
    refine (integral_mono (iΨ Q0) ((iO 0 Q0).add (integrable_const _)) fun p => H.off_back 0 C _ _).trans (le_of_eq ?_)
    rw [integral_add' (iO 0 Q0) (integrable_const _), integral_const, probReal_univ, one_smul]; rfl
  have l0 : 0 ≤ S.lone ε := (abs_nonneg _).trans (bilin_le (S.z_le t₀) (S.z_le t₀) (S.Q - trail S.A k)) |>.trans (le_add_of_nonneg_right ((abs_nonneg _).trans (H.drag 0 t₀ t₀)))
  have ne : Nonempty (S.c.J × T) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have := Rung.base_ne S.c (ρ := S.ρ)
    exact NeZero.ne (S.c.base S.ρ) (Measure.eq_zero_of_isEmpty _)
  have nA : Nonempty (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    have : IsEmpty ((((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T)) := ⟨fun p => hn.false p.1⟩
    exact IsProbabilityMeasure.ne_zero Q0 (Measure.eq_zero_of_isEmpty Q0)
  obtain ⟨x₀⟩ := ne
  obtain ⟨ω₀⟩ := nA
  have p0 : 0 ≤ S.pairs (E.card / N) η ε b := (abs_nonneg _).trans (H.duet_le E 0 ω₀ x₀ x₀)
  have g := (S.swing E).mean_grow S.c (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) (H.solo_le E) (H.duet_le E) l0 p0 mΨ bΨ (fun x => size1_nonneg _) 0 θ
  rw [S.swing_mean, S.swing_mean, sub_zero, abs_of_nonneg h0] at g
  have k0 : 0 ≤ 2 * ((2:ℕ):ℝ) * (S.lone ε + (2 * ((2:ℕ):ℝ) + 3) * S.pairs (E.card / N) η ε b) := by positivity
  have w : Real.exp (2 * ((2:ℕ):ℝ) * (S.lone ε + (2 * ((2:ℕ):ℝ) + 3) * S.pairs (E.card / N) η ε b) * θ) ≤ S.boost (E.card / N) η ε b := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 k0)
  have a00 : 0 ≤ (S.band 0).av E 2 (fun _ x => Ψ x) := by rw [f0]; exact integral_nonneg fun p => size1_nonneg _
  have u : (S.band θ).av E 2 (fun _ x => Ψ x) ≤ S.boost (E.card / N) η ε b * ((S.band 0).dev E C + S.slip N η) := g.trans ((mul_le_mul_of_nonneg_right w a00).trans (mul_le_mul_of_nonneg_left c0 (Real.exp_pos _).le))
  exact c1.trans (add_le_add u le_rfl)

/-- The bound for the rate. -/
def toil (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) (t : Sharp S.h) (q η ε b δ e D : ℝ) : ℝ :=
  2 * ε + (q * (Fintype.card r * (Fintype.card r * (S.h.L * η * S.h.L))) + q * (Fintype.card r * (Fintype.card r * (t.toll * (S.girth * D)))) + S.girth * δ + S.R ^ 2 * (Fintype.card r * (b * (D + e))))

/-- **The rate of change is small.** -/
theorem Near.flow_le (h1 : ∀ i, s i < 1) (hm : StrictMono s) (t : Sharp S.h) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (E : Finset (Fin M)) (θ : ℝ) {δ : ℝ}
    (hδ : ∫ x, size1 (((E.card / N : ℝ)) • hatOf S.ν s S.h (fun α l β => C l α β) (passed s x) - trail S.A (passed s x)) ∂uniform ≤ δ)
    (hQ : ∀ α β, S.Q α β = trail S.A k α β - ((∫ x, (trail S.A (passed s x) * trail C (passed s x)) α β ∂uniform) + ∫ x, (trail C (passed s x) * trail S.A (passed s x)) α β ∂uniform) / 2) :
    |(S.swing E).flow S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ| ≤ S.toil t (E.card / N) η ε b δ (S.slip N η) ((S.band θ).dev E C) := by
  have pl := (S.band θ).pull S.z_meas S.z_le hC h1 hm t E (P := S.shift) (L := S.lapse) S.shift_meas S.lapse_meas S.lapse_le H.N0 H.near (A := trail S.A) H.path
    (e := S.slip N η) (fun p => H.off_back θ C _ _) hδ
  have ba := (S.band θ).balance S.z_meas S.z_le h1 hm E (P := S.Q - trail S.A k) (g₀ := fun d => trail S.A d * trail C d) (g₁ := fun d => trail C d * trail S.A d) fun α β => by
    rw [Matrix.sub_apply, hQ α β]; ring
  have q1 : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 1 → S.c.J × T) => (p.1, p.2 0) := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  have q2 : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => (p.1, (p.2 0, p.2 1)) :=
    measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have ms : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 1 → S.c.J × T) => (S.swing E).solo S.c θ p.1 (p.2 0) := by
    have h := ((S.swing E).solo_meas S.c θ).comp q1
    exact h
  have md : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => (S.swing E).duet S.c θ p.1 (p.2 0) (p.2 1) := by
    have h := ((S.swing E).duet_meas S.c θ).comp q2
    exact h
  have z1 (α : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 1 → S.c.J × T) => S.z (p.2 0).2 α := (S.z_meas α).comp ((S.band θ).state_at 0)
  have z2 (b : Fin 2) (α : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => S.z (p.2 b).2 α := (S.z_meas α).comp ((S.band θ).state_at b)
  have n1 := S.av_near θ E 1 (Φ := fun ω x => (S.swing E).solo S.c θ ω (x 0)) (Φ' := fun _ x => bilin (S.z (x 0).2) (S.Q - trail S.A k) (S.z (x 0).2)) ms
    (bilin_meas z1 z1 (P := fun _ => S.Q - trail S.A k) fun _ _ => measurable_const) (fun ω x => H.solo_le E θ ω (x 0)) (ε := ε) fun ω x => by
      rw [S.swing_solo, add_sub_cancel_left]; exact H.drag _ _ _
  have mr : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × T) => (S.band θ).rows E S.shift p.1 (p.2 0) (p.2 1) - bilin (S.z (p.2 0).2) (trail S.A (S.c.dist (p.2 0).1 (p.2 1).1)) (S.z (p.2 1).2) := by
    have a := (S.band θ).rows_meas E S.shift_meas
    have b := bilin_meas (z2 0) (z2 1) fun α β => (S.band θ).dep_meas fun d => trail S.A d α β
    exact a.sub b
  have n2 := S.av_near θ E 2 (Φ := fun ω x => (S.swing E).duet S.c θ ω (x 0) (x 1)) (Φ' := fun ω x => (S.band θ).rows E S.shift ω (x 0) (x 1) - bilin (S.z (x 0).2) (trail S.A (S.c.dist (x 0).1 (x 1).1)) (S.z (x 1).2)) md
    mr (fun ω x => H.duet_le E θ ω (x 0) (x 1)) (ε := ε) fun ω x => by
      rw [S.swing_duet]
      change |S.cross θ E ω (x 0) (x 1) + (_ - _) - (S.cross θ E ω (x 0) (x 1) - _)| ≤ ε
      rw [show ∀ a b c : ℝ, a + (b - c) - (a - c) = b by intros; ring]
      exact H.drag _ _ _
  have key (f1 d2 a1 r2 v0 v1 B : ℝ) (p : |r2 + 1 / 2 * v0 + 1 / 2 * v1| ≤ B) (q : a1 + 1 / 2 * v0 + 1 / 2 * v1 = 0) (u : |f1 - a1| ≤ ε) (v : |d2 - r2| ≤ ε) : |f1 - d2| ≤ 2 * ε + B := by
    rw [abs_le] at p u v ⊢
    constructor <;> linarith [p.1, p.2, u.1, u.2, v.1, v.2]
  rw [Swing.flow, S.swing_mean, S.swing_mean]
  exact key _ _ _ _ _ _ _ pl ba n1 n2

/-- **The change of the mean log normalizer along the exchange.** -/
theorem Near.level_le (h1 : ∀ i, s i < 1) (hm : StrictMono s) (t : Sharp S.h) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (E : Finset (Fin M)) {δ : ℝ} (b0 : 0 ≤ b)
    (hδ : ∫ x, size1 (((E.card / N : ℝ)) • hatOf S.ν s S.h (fun α l β => C l α β) (passed s x) - trail S.A (passed s x)) ∂uniform ≤ δ)
    (hQ : ∀ α β, S.Q α β = trail S.A k α β - ((∫ x, (trail S.A (passed s x) * trail C (passed s x)) α β ∂uniform) + ∫ x, (trail C (passed s x) * trail S.A (passed s x)) α β ∂uniform) / 2) :
    |(S.band (Real.pi / 2)).level E - (S.band 0).level E| ≤ S.toil t (E.card / N) η ε b δ (S.slip N η) (S.boost (E.card / N) η ε b * ((S.band 0).dev E C + S.slip N η) + S.slip N η) * (Real.pi / 2) := by
  have hp : (0:ℝ) ≤ Real.pi / 2 := by positivity
  have h := ((S.swing E).rise S.c (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) S.h0 hp).2
  rw [S.swing_level, S.swing_level] at h
  rw [h]
  have g := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Real.pi / 2) (f := fun θ => Real.sin θ * Real.cos θ * (S.swing E).flow S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ)
    (C := S.toil t (E.card / N) η ε b δ (S.slip N η) (S.boost (E.card / N) η ε b * ((S.band 0).dev E C + S.slip N η) + S.slip N η)) fun θ hθ => by
      rw [uIoc_of_le hp] at hθ
      have f := H.flow_le h1 hm t hC E θ hδ hQ
      have d := H.dev_le hC E hθ.1.le hθ.2
      have q0 : (0:ℝ) ≤ E.card / N := div_nonneg (Nat.cast_nonneg _) H.N0.le
      have m : S.toil t (E.card / N) η ε b δ (S.slip N η) ((S.band θ).dev E C) ≤ S.toil t (E.card / N) η ε b δ (S.slip N η) (S.boost (E.card / N) η ε b * ((S.band 0).dev E C + S.slip N η) + S.slip N η) := by
        have := t.toll_nonneg
        have := S.girth_nonneg
        unfold toil
        gcongr
      rw [Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans (f.trans m)
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
  rwa [sub_zero, abs_of_nonneg hp, Real.norm_eq_abs] at g
end Hoist
end Projection.Gibbs
#print axioms Projection.Gibbs.Hoist.Near.dev_le
#print axioms Projection.Gibbs.Hoist.Near.level_le
