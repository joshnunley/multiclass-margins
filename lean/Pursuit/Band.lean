import Pursuit.Scene
/-! **A system of rows whose inputs come from a general frame.** The state is a point of a measurable
space with a frame for each state. The rest of the energy uses other marks. Each row can be exchanged
for its version on the tree, which tests functions of its inputs. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- The marks: those of the rows, the spare ones, and the others. -/
abbrev Bench (M : ℕ) (a r Z : Type) : Type := (Fin M × a) ⊕ (r ⊕ Z)

/-- The spare marks. -/
def bare {M : ℕ} {a r Z : Type} : Bench M a r Z → Bool
  | .inr (.inl _) => true
  | _ => false

/-- A system of rows with a general state space. -/
structure Band (r : Type) [Fintype r] [DecidableEq r] {k : ℕ} (s : Fin k → ℝ) (M : ℕ) (a Z : Type) [Fintype a] [Fintype Z] (Y U : Type) [MeasurableSpace Y] [MeasurableSpace U] where
  F : U → Matrix a r ℝ
  F_meas : ∀ x α, Measurable fun u => F u x α
  unit : ∀ u, (F u)ᵀ * F u = 1
  h : Pot Y r
  W : Coef Z k → U → ℝ
  W_meas : Measurable (Function.uncurry W)
  e : ℝ
  K : ℝ
  K0 : 0 ≤ K
  W_le : ∀ m u, |W m u| ≤ e + K * ∑ l, mass1 (m l)
  h0 : ∀ i, 0 < s i
  c : Bush (gauss (Bench M a r Z)) k s
  ρ : Measure U
  ν : Measure Y
  [pρ : IsProbabilityMeasure ρ]
  [pν : IsProbabilityMeasure ν]

attribute [instance] Band.pρ Band.pν

namespace Band
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M : ℕ} {a Z : Type} [Fintype a] [Fintype Z] {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
  (S : Band r s M a Z Y U)

/-- The direction of an input of a row. -/
def ray (i : Fin M) (α : r) (u : U) : Coef (Bench M a r Z) k := fun l => Sum.elim (fun p => if p.1 = i then (if (l:ℕ) = 0 then S.F u p.2 α else 0) else 0) fun _ => 0

/-- The direction of an input that uses the spare marks. -/
def shade (M : ℕ) (a Z : Type) (C : Fin (k + 1) → Mat r) (α : r) : Coef (Bench M a r Z) k := fun l => Sum.elim (fun _ => 0) (Sum.elim (fun β => C l α β) fun _ => 0)

theorem ray_meet (u u' : U) (i : Fin M) (α β : r) (d : ℕ) : meet d (S.ray i α u) (S.ray i β u') = ((S.F u)ᵀ * S.F u') α β := by
  have e (l : Fin (k + 1)) : ∑ x, S.ray i α u l x * S.ray i β u' l x = if (l:ℕ) = 0 then ((S.F u)ᵀ * S.F u') α β else 0 := by
    simp only [Fintype.sum_sum_type, ray, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    split_ifs
    · rw [mul_apply]; rfl
    · simp
  simp only [meet, e]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [if_neg (show ¬(l:ℕ) = 0 from fun h => hl (Fin.ext (by simpa using h))), ite_self]
  · simp

theorem shade_meet (C : Fin (k + 1) → Mat r) (α β : r) (d : ℕ) : meet d (shade M a Z C α) (shade M a Z C β) = trail C d α β := by
  rw [trail_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [Fintype.sum_sum_type, shade, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · rfl

/-- **The energy** with the rows in a set. -/
def en (E : Finset (Fin M)) (y : Fin M → Y) (m : Coef (Bench M a r Z) k) (u : U) : ℝ := S.W (fun l z => m l (.inr (.inr z))) u + ∑ i ∈ E, S.h.f (y i) fun α => pair (S.ray i α u) m

theorem ray_calm (u : U) (i : Fin M) (α : r) {m m' : Coef (Bench M a r Z) k} (h : ∀ l x, m l (.inl (i, x)) = m' l (.inl (i, x))) : pair (S.ray i α u) m = pair (S.ray i α u) m' := by
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_sum_type, ray, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨j, x⟩
  by_cases hj : j = i
  · subst hj; rw [h]
  · simp only [if_neg hj, zero_mul]

theorem en_congr {E : Finset (Fin M)} {y y' : Fin M → Y} {m m' : Coef (Bench M a r Z) k} (u : U) (hy : ∀ i ∈ E, y i = y' i) (h1 : ∀ i ∈ E, ∀ l x, m l (.inl (i, x)) = m' l (.inl (i, x)))
    (h2 : ∀ l z, m l (.inr (.inr z)) = m' l (.inr (.inr z))) : S.en E y m u = S.en E y' m' u := by
  simp only [en, h2]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hy i hi]
  congr 1
  funext α
  exact S.ray_calm u i α (h1 i hi)

theorem ray_meas (i : Fin M) (α : r) : Measurable (S.ray i α) := by
  refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun x => ?_
  rcases x with x | x
  · simp only [ray, Sum.elim_inl]
    split_ifs
    · exact S.F_meas _ _
    · exact measurable_const
    · exact measurable_const
  · exact measurable_const

theorem ray_le (i : Fin M) (α : r) (u : U) (l : Fin (k + 1)) (x : Bench M a r Z) : |S.ray i α u l x| ≤ 1 := by
  refine (coef_sq_le _ l x).trans (le_of_eq ?_)
  rw [ray_meet, S.unit, one_apply_eq, Real.sqrt_one]

theorem en_meas (E : Finset (Fin M)) : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => S.en E q.1.1 q.1.2 q.2 := by
  have mw : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => ((fun l z => q.1.2 l (.inr (.inr z)) : Coef Z k), q.2) :=
    (measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun z => (measurable_pi_apply _).comp ((measurable_pi_apply l).comp measurable_fst.snd)).prodMk measurable_snd
  have w : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => S.W (fun l z => q.1.2 l (.inr (.inr z))) q.2 := by
    have := S.W_meas.comp mw
    exact this
  have m1 : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
  have b (i : Fin M) : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => S.h.f (q.1.1 i) fun α => pair (S.ray i α q.2) q.1.2 := by
    have a1 (α : r) : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => pair (S.ray i α q.2) q.1.2 := by
      have := (pair_form (S.ray_meas i α)).comp m1
      exact this
    have p : Measurable fun q : ((Fin M → Y) × Coef (Bench M a r Z) k) × U => (q.1.1 i, fun α => pair (S.ray i α q.2) q.1.2) :=
      ((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pi_lambda _ a1)
    have := S.h.f_meas.comp p
    exact this
  exact w.add (Finset.measurable_fun_sum _ fun i _ => b i)

theorem mass_part (m : Coef (Bench M a r Z) k) (l : Fin (k + 1)) : mass1 (fun z => m l (.inr (.inr z))) ≤ mass1 (m l) := by
  simp only [mass1, Fintype.sum_sum_type]
  have h1 : 0 ≤ ∑ x, |m l (.inl x)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ x, |m l (.inr (.inl x))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith

theorem en_le (E : Finset (Fin M)) (y : Fin M → Y) (m : Coef (Bench M a r Z) k) (u : U) : |S.en E y m u| ≤ (S.e + E.card * S.h.b) + S.K * ∑ l, mass1 (m l) := by
  have h1 := (S.W_le (fun l z => m l (.inr (.inr z))) u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ => mass_part m l) S.K0))
  have h2 : |∑ i ∈ E, S.h.f (y i) fun α => pair (S.ray i α u) m| ≤ E.card * S.h.b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => S.h.f_le _ _).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))

/-- The energy at the marks of a leaf. -/
def H (E : Finset (Fin M)) (z : ((Fin M → Y) × (Bench M a r Z → ℝ)) × (Fin k → Bench M a r Z → ℝ)) (u : U) : ℝ := S.en E z.1.1 (Fin.cons z.1.2 z.2) u

theorem load (E : Finset (Fin M)) : Load (fun x => S.K * mass1 x) (fun p : (Fin M → Y) × (Bench M a r Z → ℝ) => (S.e + E.card * S.h.b) + S.K * mass1 p.2) (S.H E) where
  meas := (S.en_meas E).comp ((measurable_fst.fst.fst.prodMk Rung.cons_state).prodMk measurable_snd)
  grow p z u := by
    refine (S.en_le E _ _ _).trans (le_of_eq ?_)
    rw [Rung.cons_mass, ← Finset.mul_sum]; ring

/-- The averages. -/
def av (E : Finset (Fin M)) (n : ℕ) (Φ : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A → (Fin n → S.c.J × U) → ℝ) : ℝ :=
  draws (((Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z))).prod S.c.μ) (fun ω => (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)) n Φ

/-- The mean log normalizer. -/
def level (E : Finset (Fin M)) : ℝ := ∫ ω, S.c.press S.ρ (S.H E) ω ∂((Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z))).prod S.c.μ

/-- The inputs of a row in a state. -/
def input (i : Fin M) (ω : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (z : S.c.J × U) (α : r) : ℝ := pair (S.ray i α z.2) (marks S.c ω z.1)

/-- The distance of the overlap from a path. -/
def off (C : Fin (k + 1) → Mat r) (z z' : S.c.J × U) : ℝ := ∑ α, ∑ β, |trail C (S.c.dist z.1 z'.1) α β - ((S.F z.2)ᵀ * S.F z'.2) α β|

/-- Its average. -/
def dev (E : Finset (Fin M)) (C : Fin (k + 1) → Mat r) : ℝ := S.av E 2 fun _ z => S.off C (z 0) (z 1)

/-- **One row next to its version on the tree.** -/
def rung (E : Finset (Fin M)) (i : Fin M) (hi : i ∉ E) (C : Fin (k + 1) → Mat r) (hC : ∑ l, C l * (C l)ᵀ = 1) : Rung (Bench M a r Z) k (Fin M → Y) Y U r (fun z => bare z = true) where
  H := S.en E
  H_meas := S.en_meas E
  e := S.e + E.card * S.h.b
  C := S.K
  C0 := S.K0
  grow := S.en_le E
  blind _ _ u := S.en_congr u (fun _ _ => rfl) (fun _ _ _ _ => rfl) fun _ _ => rfl
  a α := shade M a Z C α
  t := S.ray i
  t_meas := S.ray_meas i
  D := 1
  D0 := zero_le_one
  a_le α j z := by
    refine (coef_sq_le _ j z).trans (le_of_eq ?_)
    rw [shade_meet, trail_top, hC, one_apply_eq, Real.sqrt_one]
  t_le α u j z := S.ray_le i α u j z
  a_in α j z hz := by
    rcases z with z | z | z
    · rfl
    · exact absurd rfl hz
    · rfl
  t_out α u j z hz := by
    rcases z with z | z
    · exact absurd hz (by simp [bare])
    · rfl
  diag u α β := by rw [ray_meet, S.unit, shade_meet, trail_top, hC]
  v := 1
  v_le α := by rw [shade_meet, trail_top, hC, one_apply_eq]
  calm α u d ε y m u' := by
    have ne {j : Fin M} (hj : j ∈ E) : j ≠ i := fun e => hi (e ▸ hj)
    refine S.en_congr u' (fun _ _ => rfl) (fun j hj l x => ?_) fun l z => ?_
    · simp [ray, ne hj]
    · simp [ray]
  f := S.h.f
  f1 := S.h.f1
  f2 := S.h.f2
  f_meas := S.h.f_meas
  f1_meas := S.h.f1_meas
  f2_meas := S.h.f2_meas
  der1 := S.h.der1
  der2 := S.h.der2
  b := S.h.b
  f_le := S.h.f_le
  L := S.h.L
  L0 := S.h.L0
  f1_le := S.h.f1_le
  f2_le := S.h.f2_le

variable [MeasurableSpace r] [MeasurableSingletonClass r] {E : Finset (Fin M)} {i : Fin M} (hi : i ∉ E) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

theorem rest_eq (y₀ : Y) : (S.rung E i hi C hC).rest (Rig.others i y₀) = S.H E := by
  funext z u
  refine S.en_congr u (fun j hj => ?_) (fun _ _ _ _ => rfl) fun _ _ => rfl
  have : j ≠ i := fun e => hi (e ▸ hj)
  simp only [Rig.others, mute, this, if_false]

theorem live_eq (y₀ : Y) : (S.rung E i hi C hC).live (Rig.others i y₀) (fun y => y i) = S.H (insert i E) := by
  funext z u
  rw [Rung.live, S.rest_eq hi hC y₀, H, H, en, en, Finset.sum_insert hi]
  change _ + S.h.f (z.1.1 i) (fun α => pair (S.ray i α u) (Fin.cons z.1.2 z.2)) = _
  ring

theorem rung_feed (x : Bench M a r Z → ℝ) (z : Fin k → Bench M a r Z → ℝ) :
    (S.rung E i hi C hC).feed x z = drive (fun α l β => C l α β) (fun β => x (.inr (.inl β))) fun i β => z i (.inr (.inl β)) := by
  funext α
  change pair (shade M a Z C α) (Fin.cons x z) = pair (fun l β => C l α β) (Fin.cons (fun β => x (.inr (.inl β))) fun i β => z i (.inr (.inl β)))
  have e (j : Fin (k + 1)) (β : r) : (Fin.cons x z : Coef (Bench M a r Z) k) j (.inr (.inl β)) = (Fin.cons (fun β => x (.inr (.inl β))) fun i β => z i (.inr (.inl β)) : Coef r k) j β := by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_sum_type, shade, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add, e]

theorem live_av_eq (y₀ : Y) (n : ℕ) (Φ : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A → (Fin n → S.c.J × U) → ℝ) :
    (S.rung E i hi C hC).live_av S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) (Rig.others i y₀) (fun y => y i) n Φ = S.av (insert i E) n Φ := by
  rw [Rung.live_av, S.live_eq hi hC y₀]; rfl

theorem miss_eq (z z' : S.c.J × U) : (S.rung E i hi C hC).miss S.c z z' = S.off C z z' := by
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  change |meet _ (shade M a Z C α) (shade M a Z C β) - meet _ (S.ray i α z.2) (S.ray i β z'.2)| = _
  rw [shade_meet, ray_meet]

theorem miss_av (y₀ : Y) : ((S.rung E i hi C hC).live_av S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) (Rig.others i y₀) (fun y => y i) 2 fun _ z => (S.rung E i hi C hC).miss S.c (z 0) (z 1)) =
    S.dev (insert i E) C := by
  rw [S.live_av_eq hi hC y₀, dev]
  simp only [S.miss_eq hi hC]

include S in
theorem label : Nonempty Y := S.ν.nonempty_of_neZero

theorem bare_inj : Function.Injective (fun β : r => (.inr (.inl β) : Bench M a r Z)) := fun a b e => by simpa using e

include hC in
/-- **A test of one row.** -/
theorem row_test {n : ℕ} (p q : Fin n) (hin : i ∈ E) {G : (Fin n → S.c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁)
    (inv : ∀ π : Equiv.Perm S.c.J, (∀ i j, S.c.dist (π i) (π j) = S.c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (Fin n → U) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) (g₁ g₂ : Gauge Y r) :
    |S.av E n (fun ω z => G (fun i => (z i).1) * F (fun i => (z i).2) * (g₁.q (ω.1.1 i) (S.input i ω (z p)) * g₂.q (ω.1.1 i) (S.input i ω (z q)))) -
      S.av E n fun _ z => G (fun i => (z i).1) * F (fun i => (z i).2) * meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => g₁.q y x * g₂.q y x') (S.c.dist (z p).1 (z q).1)| ≤
      16 * n * (n + 1) * (C₁ * C₂ * ((S.h.L + (2 * g₁.R + 4 * g₁.R ^ 2) + (2 * g₂.R + 4 * g₂.R ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C))) := by
  obtain ⟨y₀⟩ := S.label
  have hi : i ∉ E.erase i := Finset.notMem_erase i E
  obtain ⟨σ₁, pσ, hp⟩ := Rig.rung_split (M := M) (i := i) y₀ S.ν
  have t := (S.rung (E.erase i) i hi C hC).row_all (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) (σ₁ := σ₁) (σ₂ := S.ν) S.c (Scene.pick_meas i y₀) (measurable_pi_apply i) (Stir.top S.c) S.h0 hp p q hG inv mF hF g₁ g₂
  rw [S.miss_av hi hC y₀, S.live_av_eq hi hC y₀, S.live_av_eq hi hC y₀, Finset.insert_erase hin] at t
  have e (d : ℕ) := (S.rung (E.erase i) i hi C hC).mean_eq (ν := S.ν) S.h0 (bare_inj (M := M) (a := a) (Z := Z)) (h := S.h) (C := fun α l β => C l α β) (fun _ => rfl) rfl
      (fun x z => S.rung_feed hi hC x z) (g := fun y x x' => g₁.q y x * g₂.q y x')
      ((g₁.q_meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul (g₂.q_meas.comp (measurable_fst.prodMk measurable_snd.snd))) d
  simp only [e] at t
  exact t
end Band
end Projection.Gibbs
#print axioms Projection.Gibbs.Band.row_test
