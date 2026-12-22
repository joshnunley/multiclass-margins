import Pursuit.Rung
/-! **A test of one row.** The average of a function of the states and of the inputs of one row at two
replicas is close to the average in which the row is replaced by its mean on the tree at the common
depth of the two leaves. The error is the mean distance between the covariances. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

namespace Test
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] {φ : Field Ω T} {G : Measure S} {κ : Type} [Fintype κ] {B : Blend φ G κ}

/-- The same function when the state has a coin that it does not use. -/
def lift (t t' : Test B) : Test t'.mark where
  q ω z := t.q ω z.1
  q1 α ω z := t.q1 α ω z.1
  q2 α β ω z := t.q2 α β ω z.1
  q_meas := t.q_meas.comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  q1_meas α := (t.q1_meas α).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  q2_meas α β := (t.q2_meas α β).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  q_calm ε u ω z := t.q_calm ε u ω z.1
  q1_calm α ε u ω z := t.q1_calm α ε u ω z.1
  der1 ω z := t.der1 ω z.1
  der2 α ω z := t.der2 α ω z.1
  R := t.R
  R0 := t.R0
  q_le ω z := t.q_le ω z.1
  q1_le α ω z := t.q1_le α ω z.1
  q2_le α β ω z := t.q2_le α β ω z.1

variable [SigmaFinite G] [NeZero G]

/-- The constant in the comparison of two tests. -/
def cost (t₁ t₂ : Test B) : ℝ := (t₂.lift t₁).cap ^ 2

/-- **Two functions of the inputs at two replicas.** -/
theorem two_near (h : B.Even) (t₁ t₂ : Test B) {n : ℕ} (l l' : Fin n) {Φ : (Fin n → S) → ℝ} (m : Measurable Φ) {C : ℝ} (hC : ∀ s, |Φ s| ≤ C)
    {θ₁ θ₂ D : ℝ} (h12 : θ₁ ≤ θ₂) (hD : ∀ θ ∈ Icc θ₁ θ₂, B.off θ ≤ D) :
    |(B.at' θ₂).av n (fun ω s => Φ s * (t₁.at' θ₂ ω (s l) * t₂.at' θ₂ ω (s l'))) - (B.at' θ₁).av n fun ω s => Φ s * (t₁.at' θ₁ ω (s l) * t₂.at' θ₁ ω (s l'))| ≤
      4 * n * (n + 1) * (C * (t₁.cost t₂ * D)) * (θ₂ - θ₁) := by
  let u := t₂.lift t₁
  let Ψ : (Fin n → (S × Bool) × Bool) → ℝ := fun s => (Φ (fun i => (s i).1.1) * sgn (s l).1.2) * sgn (s l').2
  have mΨ1 : Measurable fun s : Fin n → S × Bool => Φ (fun i => (s i).1) * sgn (s l).2 :=
    (m.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)).mul ((measurable_of_countable sgn).comp (measurable_pi_apply l).snd)
  have mΨ : Measurable Ψ := (mΨ1.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)).mul ((measurable_of_countable sgn).comp (measurable_pi_apply l').snd)
  have b1 (s : Fin n → S × Bool) : |Φ (fun i => (s i).1) * sgn (s l).2| ≤ C := by rw [abs_mul, sgn_abs, mul_one]; exact hC _
  have bΨ (s) : |Ψ s| ≤ C := by
    change |_ * _| ≤ C
    rw [abs_mul, sgn_abs, mul_one]; exact b1 fun i => (s i).1
  have e (θ : ℝ) : u.mark.level Ψ θ = (B.at' θ).av n fun ω s => Φ s * (t₁.at' θ ω (s l) * t₂.at' θ ω (s l')) := by
    have a := u.mark_av θ (some l') (Φ := fun _ s => Φ (fun i => (s i).1) * sgn (s l).2) (mΨ1.comp measurable_snd) fun _ => b1
    have mt : Measurable (Function.uncurry fun ω (s : Fin n → S) => Φ s * t₂.at' θ ω (s l')) := by
      have c := (t₂.at_meas θ).comp (measurable_fst.prodMk ((measurable_pi_apply l').comp measurable_snd) : Measurable fun p : Ω × (Fin n → S) => (p.1, p.2 l'))
      exact (m.comp measurable_snd).mul c
    have bt (ω) (s : Fin n → S) : |Φ s * t₂.at' θ ω (s l')| ≤ C * (1 / 2) := by
      rw [abs_mul]
      exact mul_le_mul (hC s) (t₂.q_le _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (hC s))
    have a' := t₁.mark_av θ (some l) (Φ := fun ω s => Φ s * t₂.at' θ ω (s l')) mt bt
    simp only [Option.elim_some] at a a'
    refine a.trans (Eq.trans ?_ (a'.trans ?_))
    · congr 1
      funext ω s
      change Φ (fun i => (s i).1) * sgn (s l).2 * t₂.at' θ ω (s l').1 = _
      ring
    · congr 1
      funext ω s
      ring
  have r := (u.mark_even (t₁.mark_even h)).level_near mΨ bΨ h12 (D := D) fun θ hθ => by
    rw [u.mark_off, t₁.mark_off]; exact hD θ hθ
  rwa [e, e] at r
end Test

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure P₀} [IsProbabilityMeasure σ] {ψ : Field ((P₀ × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (hW : Whole σ c ψ)
  {ρ : Measure U} [IsProbabilityMeasure ρ] {σ₁ : Measure Y₁} {σ₂ : Measure Y₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]

/-- The marks in a set. -/
abbrev part (B : ι → Prop) [DecidablePred B] : Measure (ι → ℝ) := (gauss ι).map (mute B 0)

instance part_prob (B : ι → Prop) [DecidablePred B] : IsProbabilityMeasure (part B) := Measure.isProbabilityMeasure_map (mute_meas B 0).aemeasurable

theorem core_load : Load (fun y => R.C * mass1 y) (fun p : Y₁ × (ι → ℝ) => R.e + R.C * mass1 p.2) R.core where
  meas := by
    have h : Measurable fun q : ((Y₁ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((q.1.1.1, (Fin.cons q.1.1.2 q.1.2 : Coef ι k)), q.2) :=
      (measurable_fst.fst.fst.prodMk cons_state).prodMk measurable_snd
    exact R.H_meas.comp h
  grow p z u := by
    refine (R.grow _ _ _).trans (le_of_eq ?_)
    rw [cons_mass, ← Finset.mul_sum]; ring

theorem cons_free {Q : Type} [MeasurableSpace Q] : Measurable fun q : (Q × (ι → ℝ)) × (Fin k → ι → ℝ) => (Fin.cons q.1.2 q.2 : Coef ι k) :=
  cons_meas.comp (measurable_fst.snd.prodMk measurable_snd)

/-- The inputs of the second version. -/
def feed (x : ι → ℝ) (z : Fin k → ι → ℝ) (α : κ) : ℝ := pair (R.a α) (Fin.cons x z)

theorem feed_mute (x : ι → ℝ) (z : Fin k → ι → ℝ) : R.feed (mute (fun i => ¬A i) 0 x) (fun i => mute (fun i => ¬A i) 0 (z i)) = R.feed x z :=
  funext fun α => by rw [feed, cons_mute, R.pair_a, feed]

theorem feed_meas {Q : Type} [MeasurableSpace Q] : Measurable fun q : (Q × (ι → ℝ)) × (Fin k → ι → ℝ) => R.feed q.1.2 q.2 :=
  measurable_pi_lambda _ fun α => by
    have a := (pair_form (U := Unit) (t := fun _ => R.a α) measurable_const).comp ((cons_free (Q := Q)).prodMk measurable_const : Measurable fun q : (Q × (ι → ℝ)) × (Fin k → ι → ℝ) => ((Fin.cons q.1.2 q.2 : Coef ι k), ()))
    exact a

theorem bar_tame : Tame (fun y => 0 * mass1 y) (fun _ : Y₂ × (ι → ℝ) => R.b) R.bar where
  meas := R.f_meas.comp (measurable_fst.fst.prodMk R.feed_meas)
  grow p x := by
    simp only [zero_mul, Finset.sum_const_zero, add_zero]
    exact R.f_le _ _

/-- The mean of a function of the inputs at two leaves with a given common depth. -/
def mean (σ₂ : Measure Y₂) (s : Fin k → ℝ) (g : Y₂ → (κ → ℝ) → (κ → ℝ) → ℝ) (d : ℕ) : ℝ :=
  ∫ q, g q.1.1 (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2) ∂((σ₂.prod (part fun i => ¬A i)) ⊗ₘ lanes (part fun i => ¬A i) k s R.bar d)

theorem mean_le (hs : ∀ i, 0 < s i) {g : Y₂ → (κ → ℝ) → (κ → ℝ) → ℝ} {C : ℝ} (hC : ∀ y x x', |g y x x'| ≤ C) (d : ℕ) : |R.mean σ₂ s g d| ≤ C := by
  have := R.bar_tame.lanes (mute_light (fun i => ¬A i) le_rfl) hs d
  have h := norm_integral_le_of_norm_le_const (μ := (σ₂.prod (part fun i => ¬A i)) ⊗ₘ lanes (part fun i => ¬A i) k s R.bar d)
    (f := fun q => g q.1.1 (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2)) (C := C) (Eventually.of_forall fun q => hC _ _ _)
  rw [probReal_univ, mul_one] at h
  exact h

/-- **The second version of the row separates.** -/
theorem split (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hs : ∀ i, 0 < s i) (hp : MeasurePreserving (fun p => (p₁ p, p₂ p)) σ (σ₁.prod σ₂)) {n : ℕ} {l l' : Fin n} (hl : l ≠ l')
    {G : (Fin n → c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : U × U → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) {g : Y₂ → (κ → ℝ) → (κ → ℝ) → ℝ} (mg : Measurable fun q : Y₂ × ((κ → ℝ) × (κ → ℝ)) => g q.1 q.2.1 q.2.2)
    {C₃ : ℝ} (hg : ∀ y x x', |g y x x'| ≤ C₃) :
    draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.still p₁ p₂) ω)) n
        (fun ω z => G (fun i => (z i).1) * (F ((z l).2, (z l').2) * g (p₂ ω.1.1) (fun α => pair (R.a α) (marks c ω (z l).1)) fun α => pair (R.a α) (marks c ω (z l').1))) =
      draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.still p₁ p₂) ω)) n
        fun _ z => (G (fun i => (z i).1) * R.mean σ₂ s g (c.dist (z l).1 (z l').1)) * F ((z l).2, (z l').2) := by
  obtain ⟨y₀, -⟩ : ∃ y : Y₂, True := ⟨σ₂.nonempty_of_neZero.some, trivial⟩
  have hb₁ := mute_light A (ι := ι) R.C0
  have hb₂ := mute_light (fun i => ¬A i) (ι := ι) (le_refl (0:ℝ))
  have hπ : MeasurePreserving (fun x => (mute A 0 x, mute (fun i => ¬A i) 0 x)) (gauss ι) ((part A).prod (part fun i => ¬A i)) := mute_split A 0 _
  have hu : MeasurePreserving (fun p : P₀ × (ι → ℝ) => ((p₁ p.1, mute A 0 p.2), (p₂ p.1, mute (fun i => ¬A i) 0 p.2))) (σ.prod (gauss ι))
      ((σ₁.prod (part A)).prod (σ₂.prod (part fun i => ¬A i))) := two_splits hp hπ
  have L1 := R.core_load
  have T2 := R.bar_tame
  have ms : Measurable (Function.uncurry (R.still p₁ p₂)) := by
    have e : R.still p₁ p₂ = fun z u => R.rest p₁ z u + R.f (p₂ z.1.1) (R.feed z.1.2 z.2) := funext fun z => funext fun u => R.still_eq z u
    rw [e]
    exact (R.rest_meas m₁).add ((R.f_meas.comp ((m₂.comp measurable_fst.fst).prodMk R.feed_meas)).comp measurable_fst)
  have ld : Load (fun y => R.C * mass1 y) (fun p : P₀ × (ι → ℝ) => (R.e + R.C * mass1 p.2) + R.b) (R.still p₁ p₂) := by
    refine ⟨ms, fun p x u => ?_⟩
    rw [R.still_eq]
    have a := (R.rest_load m₁).grow p x u
    have b := R.f_le (p₂ p.1) fun α => pair (R.a α) (Fin.cons p.2 x)
    refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))
  have hb := mass1_light (ι := ι) R.C0
  let F' : ((P₀ × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ))) × (U × U) → ℝ := fun q => F q.2 * g (p₂ q.1.1.1) (R.feed q.1.1.2 q.1.2.1) (R.feed q.1.1.2 q.1.2.2)
  have mf2 {Q : Type} [MeasurableSpace Q] : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (R.feed q.1.2 q.2.1, R.feed q.1.2 q.2.2) := by
    have a := (R.feed_meas (Q := Q)).comp (measurable_fst.prodMk measurable_snd.fst : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (q.1, q.2.1))
    have b := (R.feed_meas (Q := Q)).comp (measurable_fst.prodMk measurable_snd.snd : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (q.1, q.2.2))
    exact a.prodMk b
  let f₂ : (Y₂ × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) → ℝ := fun q => g q.1.1 (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2)
  have mf₂ : Measurable f₂ := mg.comp (measurable_fst.fst.prodMk mf2)
  have mF' : Measurable F' := by
    have a : Measurable fun q : ((P₀ × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ))) => g (p₂ q.1.1) (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2) := mg.comp ((m₂.comp measurable_fst.fst).prodMk mf2)
    exact (mF.comp measurable_snd).mul (a.comp measurable_fst)
  have C20 : 0 ≤ C₂ := by
    obtain ⟨u⟩ := ρ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hF (u, u))
  have C30 : 0 ≤ C₃ := (abs_nonneg _).trans (hg y₀ 0 0)
  have bF' (q) : |F' q| ≤ C₂ * C₃ := by
    change |_ * _| ≤ _
    rw [abs_mul]; exact mul_le_mul (hF _) (hg _ _ _) (abs_nonneg _) C20
  have mb (d : ℕ) : |R.mean σ₂ s g d| ≤ C₃ := R.mean_le hs hg d
  have A1 := c.average (ρ := ρ) (σ := σ.prod (gauss ι)) hb hs ld hl hG inv mF' bF'
  have A2 := c.average (ρ := ρ) (σ := σ.prod (gauss ι)) hb hs ld hl (G := fun j => G j * R.mean σ₂ s g (c.dist (j l) (j l'))) (A := C₁ * C₃)
    (fun j => by rw [abs_mul]; exact mul_le_mul (hG j) (mb _) (abs_nonneg _) ((abs_nonneg _).trans (hG j)))
    (fun π hπ j => by simp only [inv π hπ j, hπ]) (F := fun q => F q.2) (mF.comp measurable_snd) fun q => hF q.2
  refine A1.trans (Eq.trans ?_ A2.symm)
  congr 1
  funext _ j
  rw [mul_assoc]
  congr 1
  have p1 := pair_product (ρ := ρ) hb₁ hb₂ hs hπ hu L1 T2 ms (c.dist (j l) (j l')) (F := fun q => F q.2) (mF.comp measurable_snd) mf₂
  have p2 := pair_product (ρ := ρ) hb₁ hb₂ hs hπ hu L1 T2 ms (c.dist (j l) (j l')) (F := fun q => F q.2) (mF.comp measurable_snd) (f := fun _ => 1) measurable_const
  have t2 := T2.lanes hb₂ hs (c.dist (j l) (j l'))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at p2
  have e : ∀ q, F' q = F (parts (mute A 0) (mute (fun i => ¬A i) 0) (fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) q).1.2 *
      f₂ (parts (mute A 0) (mute (fun i => ¬A i) 0) (fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) q).2 := fun q => by
    simp only [F', f₂, parts, R.feed_mute]
  refine (integral_congr_ae (Eventually.of_forall e)).trans (p1.trans ?_)
  rw [mul_comm]
  exact congrArg₂ (· * ·) rfl p2.symm
end Rung

/-- A bounded smooth function of the inputs of a row. -/
structure Gauge (Y₂ : Type) [MeasurableSpace Y₂] (κ : Type) [Fintype κ] where
  q : Y₂ → (κ → ℝ) → ℝ
  q1 : κ → Y₂ → (κ → ℝ) → ℝ
  q2 : κ → κ → Y₂ → (κ → ℝ) → ℝ
  q_meas : Measurable (Function.uncurry q)
  q1_meas : ∀ α, Measurable (Function.uncurry (q1 α))
  q2_meas : ∀ α β, Measurable (Function.uncurry (q2 α β))
  der1 : ∀ y x, HasFDerivAt (q y) (∑ α, q1 α y x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α y x, HasFDerivAt (q1 α y) (∑ β, q2 α β y x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  R : ℝ
  R0 : 0 ≤ R
  q_le : ∀ y x, |q y x| ≤ 1 / 2
  q1_le : ∀ α y x, |q1 α y x| ≤ R
  q2_le : ∀ α β y x, |q2 α β y x| ≤ R

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure P₀} [IsProbabilityMeasure σ] {ψ : Field ((P₀ × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (hW : Whole σ c ψ)
  {ρ : Measure U} [IsProbabilityMeasure ρ] {σ₁ : Measure Y₁} {σ₂ : Measure Y₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
  (m₁ : Measurable p₁) (m₂ : Measurable p₂)

/-- A function of the row in the rotation. -/
def test (g : Gauge Y₂ κ) : Test (R.blend c hW ρ m₁ m₂) where
  q ω _ := g.q (p₂ ω.1.1)
  q1 α ω _ := g.q1 α (p₂ ω.1.1)
  q2 α β ω _ := g.q2 α β (p₂ ω.1.1)
  q_meas := g.q_meas.comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  q1_meas α := (g.q1_meas α).comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  q2_meas α β := (g.q2_meas α β).comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  q_calm ε z ω _ := by
    change g.q (p₂ (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).1.1) = _
    rw [hW.fst]
  q1_calm α ε z ω _ := by
    change g.q1 α (p₂ (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).1.1) = _
    rw [hW.fst]
  der1 _ _ := g.der1 _
  der2 α _ _ := g.der2 α _
  R := g.R
  R0 := g.R0
  q_le _ _ := g.q_le _
  q1_le α _ _ := g.q1_le α _
  q2_le α β _ _ := g.q2_le α β _

/-- The averages with the first version of the row. -/
def live_av (ρ : Measure U) [IsProbabilityMeasure ρ] (σ : Measure P₀) (p₁ : P₀ → Y₁) (p₂ : P₀ → Y₂) (n : ℕ) (Φ : (P₀ × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ) : ℝ :=
  draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.live p₁ p₂) ω)) n Φ

theorem blend_av (n : ℕ) (Φ : (P₀ × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ) : ((R.blend c hW ρ m₁ m₂).at' 0).av n Φ = R.live_av c ρ σ p₁ p₂ n Φ := by
  change ∫ ω, ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => (c.base ρ).tilted ((R.blend c hW ρ m₁ m₂).E 0 ω)) ∂ψ.P = _
  simp_rw [R.blend_live c hW m₁ m₂]
  rw [hW.law]; rfl

theorem blend_top (n : ℕ) (Φ : (P₀ × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ) : ((R.blend c hW ρ m₁ m₂).at' (Real.pi / 2)).av n Φ =
    draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.still p₁ p₂) ω)) n Φ := by
  change ∫ ω, ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => (c.base ρ).tilted ((R.blend c hW ρ m₁ m₂).E (Real.pi / 2) ω)) ∂ψ.P = _
  simp_rw [R.blend_still c hW m₁ m₂]
  rw [hW.law]; rfl

/-- The difference between the covariances of the two versions of the inputs. -/
def miss (z z' : c.J × U) : ℝ := ∑ α, ∑ β, |meet (c.dist z.1 z'.1) (R.a α) (R.a β) - meet (c.dist z.1 z'.1) (R.t α z.2) (R.t β z'.2)|

theorem off_le (θ : ℝ) : (R.blend c hW ρ m₁ m₂).off θ ≤ Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1) := by
  have := base_ne c (ρ := ρ)
  rw [← R.blend_av c hW m₁ m₂]
  exact (R.blend c hW ρ m₁ m₂).off_compare (fun ω _ x => R.f_le _ x) (fun _ => rfl) θ 0

/-- The constant of the test. -/
def price (g₁ g₂ : Gauge Y₂ κ) : ℝ := (R.L + (2 * g₁.R + 4 * g₁.R ^ 2) + (2 * g₂.R + 4 * g₂.R ^ 2)) ^ 2

/-- **The test of one row.** -/
theorem row_test (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hd : ∀ j, c.dist j j = k) (hs : ∀ i, 0 < s i) (hp : MeasurePreserving (fun p => (p₁ p, p₂ p)) σ (σ₁.prod σ₂)) {n : ℕ} {l l' : Fin n} (hl : l ≠ l')
    {G : (Fin n → c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : U × U → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) (g₁ g₂ : Gauge Y₂ κ) :
    |R.live_av c ρ σ p₁ p₂ n (fun ω z => G (fun i => (z i).1) * F ((z l).2, (z l').2) *
        (g₁.q (p₂ ω.1.1) (fun α => pair (R.t α (z l).2) (marks c ω (z l).1)) * g₂.q (p₂ ω.1.1) fun α => pair (R.t α (z l').2) (marks c ω (z l').1))) -
      R.live_av c ρ σ p₁ p₂ n fun _ z => G (fun i => (z i).1) * F ((z l).2, (z l').2) * R.mean σ₂ s (fun y x x' => g₁.q y x * g₂.q y x') (c.dist (z l).1 (z l').1)| ≤
      16 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * (Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1)))) := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := base_ne c (ρ := ρ)
  let B := R.blend c hW ρ m₁ m₂
  have hE : B.Even := R.blend_even c hW m₁ m₂ hd
  set D := Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1) with hDd
  have hD : ∀ θ ∈ Icc 0 (Real.pi / 2), B.off θ ≤ D := fun θ _ => R.off_le c hW m₁ m₂ θ
  have D0 : 0 ≤ D := (B.off_nonneg 0).trans (R.off_le c hW m₁ m₂ 0)
  obtain ⟨u⟩ := ρ.nonempty_of_neZero
  obtain ⟨j⟩ : Nonempty c.J := inferInstance
  have C10 : 0 ≤ C₁ := (abs_nonneg _).trans (hG fun _ => j)
  have C20 : 0 ≤ C₂ := (abs_nonneg _).trans (hF (u, u))
  let M : ℕ → ℝ := R.mean σ₂ s fun y x x' => g₁.q y x * g₂.q y x'
  have hg (y x x') : |g₁.q y x * g₂.q y x'| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul (g₁.q_le y x) (g₂.q_le y x') (abs_nonneg _) (by norm_num)
    linarith
  have hM (d) : |M d| ≤ 1 := R.mean_le hs hg d
  let Φ : (Fin n → c.J × U) → ℝ := fun z => G (fun i => (z i).1) * F ((z l).2, (z l').2)
  have mG : Measurable fun z : Fin n → c.J × U => G fun i => (z i).1 := (measurable_of_countable G).comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)
  have mΦ : Measurable Φ := mG.mul (mF.comp ((measurable_pi_apply l).snd.prodMk (measurable_pi_apply l').snd))
  have bΦ (z) : |Φ z| ≤ C₁ * C₂ := by
    change |_ * _| ≤ _
    rw [abs_mul]; exact mul_le_mul (hG _) (hF _) (abs_nonneg _) C10
  have mm : Measurable fun z : Fin n → c.J × U => M (c.dist (z l).1 (z l').1) :=
    (measurable_of_countable fun q : c.J × c.J => M (c.dist q.1 q.2)).comp ((measurable_pi_apply l).fst.prodMk (measurable_pi_apply l').fst)
  have bM (z : Fin n → c.J × U) : |Φ z * M (c.dist (z l).1 (z l').1)| ≤ C₁ * C₂ := by
    rw [abs_mul]; exact (mul_le_mul (bΦ z) (hM _) (abs_nonneg _) (mul_nonneg C10 C20)).trans (mul_one _).le
  have h12 : (0:ℝ) ≤ Real.pi / 2 := by positivity
  have t1 := Test.two_near hE (R.test c hW (ρ := ρ) m₁ m₂ g₁) (R.test c hW (ρ := ρ) m₁ m₂ g₂) l l' mΦ bΦ h12 hD
  have t2 := hE.level_near (Ψ := fun z => Φ z * M (c.dist (z l).1 (z l').1)) (mΦ.mul mm) bM h12 hD
  have mid : (B.at' (Real.pi / 2)).av n (fun ω z => Φ z * ((R.test c hW (ρ := ρ) m₁ m₂ g₁).at' (Real.pi / 2) ω (z l) * (R.test c hW (ρ := ρ) m₁ m₂ g₂).at' (Real.pi / 2) ω (z l'))) =
      B.level (fun z => Φ z * M (c.dist (z l).1 (z l').1)) (Real.pi / 2) := by
    have sp := R.split c (ρ := ρ) m₁ m₂ hs hp hl hG inv mF hF (g := fun y x x' => g₁.q y x * g₂.q y x')
      ((g₁.q_meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul (g₂.q_meas.comp (measurable_fst.prodMk measurable_snd.snd))) hg
    rw [Blend.level, R.blend_top c hW m₁ m₂, R.blend_top c hW m₁ m₂]
    have x (ω : (P₀ × (ι → ℝ)) × c.A) (z : c.J × U) : B.X (Real.pi / 2) ω z = fun α => pair (R.a α) (marks c ω z.1) := funext fun α => by
      rw [R.blend_X, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    refine Eq.trans ?_ (sp.trans ?_)
    · congr 1
      funext ω z
      change Φ z * (g₁.q (p₂ ω.1.1) (B.X (Real.pi / 2) ω (z l)) * g₂.q (p₂ ω.1.1) (B.X (Real.pi / 2) ω (z l'))) = _
      rw [x, x, mul_assoc]
    · congr 1
      funext ω z
      change G _ * M _ * F _ = G _ * F _ * M _
      ring
  have low : (B.at' 0).av n (fun ω z => Φ z * ((R.test c hW (ρ := ρ) m₁ m₂ g₁).at' 0 ω (z l) * (R.test c hW (ρ := ρ) m₁ m₂ g₂).at' 0 ω (z l'))) =
      R.live_av c ρ σ p₁ p₂ n fun ω z => G (fun i => (z i).1) * F ((z l).2, (z l').2) *
        (g₁.q (p₂ ω.1.1) (fun α => pair (R.t α (z l).2) (marks c ω (z l).1)) * g₂.q (p₂ ω.1.1) fun α => pair (R.t α (z l').2) (marks c ω (z l').1)) := by
    rw [R.blend_av c hW m₁ m₂]
    have x (ω : (P₀ × (ι → ℝ)) × c.A) (z : c.J × U) : B.X 0 ω z = fun α => pair (R.t α z.2) (marks c ω z.1) := funext fun α => by
      rw [R.blend_X, Real.sin_zero, Real.cos_zero]; ring
    congr 1
    funext ω z
    change Φ z * (g₁.q (p₂ ω.1.1) (B.X 0 ω (z l)) * g₂.q (p₂ ω.1.1) (B.X 0 ω (z l'))) = _
    rw [x, x]
  have low' : B.level (fun z => Φ z * M (c.dist (z l).1 (z l').1)) 0 = R.live_av c ρ σ p₁ p₂ n fun _ z => G (fun i => (z i).1) * F ((z l).2, (z l').2) * M (c.dist (z l).1 (z l').1) := by
    rw [Blend.level, R.blend_av c hW m₁ m₂]
  rw [mid, low] at t1
  rw [low'] at t2
  rw [sub_zero] at t1 t2
  have cost : (R.test c hW (ρ := ρ) m₁ m₂ g₁).cost (R.test c hW (ρ := ρ) m₁ m₂ g₂) = R.price g₁ g₂ := rfl
  rw [cost] at t1
  have L2 : B.L ^ 2 ≤ R.price g₁ g₂ := by
    have r1 := g₁.R0
    have r2 := g₂.R0
    exact pow_le_pow_left₀ B.L0 (by change R.L ≤ _; nlinarith [sq_nonneg g₁.R, sq_nonneg g₂.R]) 2
  have P0 : 0 ≤ R.price g₁ g₂ := (sq_nonneg _).trans L2
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have N0 : (0:ℝ) ≤ 4 * n * (n + 1) := by positivity
  have pi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have k0 : 0 ≤ C₁ * C₂ * (R.price g₁ g₂ * D) := mul_nonneg (mul_nonneg C10 C20) (mul_nonneg P0 D0)
  have b1 : 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * (Real.pi / 2) ≤ 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * 2 :=
    mul_le_mul_of_nonneg_left pi4 (mul_nonneg N0 k0)
  have b2 : 4 * n * (n + 1) * (C₁ * C₂ * (B.L ^ 2 * D)) * (Real.pi / 2) ≤ 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * 2 := by
    refine mul_le_mul ?_ pi4 h12 (mul_nonneg N0 k0)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 D0) (mul_nonneg C10 C20)) N0
  have q1 := abs_le.mp (t1.trans b1)
  have q2 := abs_le.mp (t2.trans b2)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [q1.2, q2.1]
  · linarith [q1.1, q2.2]
end Rung
end Projection.Gibbs
#print axioms Projection.Gibbs.Rung.row_test
#print axioms Projection.Gibbs.Test.two_near
#print axioms Projection.Gibbs.Rung.split
