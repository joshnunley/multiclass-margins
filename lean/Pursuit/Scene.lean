import Pursuit.RigSeries
import Pursuit.SeriesFree
import Pursuit.RungMany
/-! **One perturbed system with a varying set of rows.** The mean log normalizer when a row is added,
averages of a function of the inputs of one row, and the comparison of averages for two sets of
rows, all with the same tree, marks and perturbation. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure P₀} [IsProbabilityMeasure σ] {ρ : Measure U} [IsProbabilityMeasure ρ]

/-- The same data without the row. -/
def hush : Rung ι k Y₁ Y₂ U κ A :=
  { R with
    f := fun _ _ => 0
    f1 := fun _ _ _ => 0
    f2 := fun _ _ _ _ => 0
    f_meas := measurable_const
    f1_meas := fun _ => measurable_const
    f2_meas := fun _ _ => measurable_const
    der1 := fun _ x => by simpa using hasFDerivAt_const (0:ℝ) x
    der2 := fun _ _ x => by simpa using hasFDerivAt_const (0:ℝ) x
    b := 0
    f_le := fun _ _ => abs_zero.le
    L := 0
    L0 := le_rfl
    f1_le := fun _ _ _ => abs_zero.le
    f2_le := fun _ _ _ _ => abs_zero.le }

theorem hush_live : R.hush.live p₁ p₂ = R.rest p₁ := by
  funext z u
  change R.rest p₁ z u + 0 = _
  rw [add_zero]

/-- **Averages with and without the row.** -/
theorem compare (m₁ : Measurable p₁) (m₂ : Measurable p₂) {n : ℕ} {Φ : (P₀ × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ} (mΦ : Measurable (Function.uncurry Φ)) {C : ℝ} (hC : ∀ ω z, |Φ ω z| ≤ C)
    (h0 : ∀ ω z, 0 ≤ Φ ω z) :
    draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.rest p₁) ω)) n Φ ≤ Real.exp (2 * n * R.b) * R.live_av c ρ σ p₁ p₂ n Φ ∧
    R.live_av c ρ σ p₁ p₂ n Φ ≤ Real.exp (2 * n * R.b) * draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.rest p₁) ω)) n Φ := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := base_ne c (ρ := ρ)
  let e := (R.blend c hW ρ m₁ m₂).at' 0
  let e' : Energy (ψ.pull (R.tag_meas c)) (c.base ρ) := (R.hush.blend c hW ρ m₁ m₂).at' 0
  have h1 : e.av n Φ = R.live_av c ρ σ p₁ p₂ n Φ := R.blend_av c hW m₁ m₂ n Φ
  have h2 : e'.av n Φ = draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.rest p₁) ω)) n Φ := by
    have a := R.hush.blend_av c hW (ρ := ρ) m₁ m₂ n Φ
    rw [live_av, R.hush_live] at a
    exact a
  have d (ω) (z : c.J × U) : |e.E ω z - e'.E ω z| ≤ R.b := by
    have a := congrFun (R.blend_live c hW (ρ := ρ) m₁ m₂ ω) z
    have b := congrFun (R.hush.blend_live c hW (ρ := ρ) m₁ m₂ ω) z
    change |(R.blend c hW ρ m₁ m₂).E 0 ω z - (R.hush.blend c hW ρ m₁ m₂).E 0 ω z| ≤ _
    rw [a, b, R.hush_live]
    simp only [Bush.energy, live, add_sub_add_left_eq_sub, add_sub_cancel_left]
    exact R.f_le _ _
  rw [← h1, ← h2]
  exact ⟨Energy.av_compare e' e (fun ω z => by rw [abs_sub_comm]; exact d ω z) mΦ hC h0, Energy.av_compare e e' d mΦ hC h0⟩
end Rung

/-- **A perturbed system** with its tree and laws. The set of rows is not fixed. -/
structure Scene (r : Type) [Fintype r] [DecidableEq r] {k : ℕ} (s : Fin k → ℝ) (M N : ℕ) (X Y J : Type) [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J] where
  P : Rig r k
  θ : ℝ
  h : Pot Y r
  h0 : ∀ i, 0 < s i
  hm : StrictMono s
  l : J → List (Name r)
  V : J → ℝ
  hV : ∀ j, 0 < V j
  hl : ∀ j, 0 < peak s (l j)
  x : J → ℝ
  c : Bush (gauss (Site M N r X ⊕ Rig.Slots N l)) k s
  ρ : Measure (St N r)
  ν : Measure Y
  [pρ : IsProbabilityMeasure ρ]
  [pν : IsProbabilityMeasure ν]

attribute [instance] Scene.pρ Scene.pν

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The marks. -/
abbrev Marks : Type := Site M N r X ⊕ Rig.Slots N S.l

/-- The system with the rows in `E`. -/
def sys (E : Finset (Fin M)) : Stir S.Marks k Y M (St N r) J := S.P.rig X N S.θ S.h E S.h0 S.hm S.l S.V S.hV S.hl

/-- The law of the disorder. -/
abbrev noise : Measure (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) := (Stir.site M S.Marks S.ν).prod S.c.μ

/-- The averages with the rows in `E`. -/
def av (E : Finset (Fin M)) (n : ℕ) (Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ) : ℝ := draws S.noise ((S.sys E).gibbs S.c S.ρ S.x) n Φ

/-- The mean log normalizer with the rows in `E`. -/
def level (E : Finset (Fin M)) : ℝ := (S.sys E).level S.c S.ρ S.ν S.x

/-- The input of a row in a state. -/
def input (i : Fin M) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : S.c.J × St N r) (α : r) : ℝ :=
  pair (wide (Rig.Slots N S.l) (S.P.row X M S.θ (fr z.2) i α)) (marks S.c ω z.1)

/-- The distance between the covariance of the inputs of a row and a path. -/
def off (C : Fin (k + 1) → Mat r) (z z' : S.c.J × St N r) : ℝ :=
  ∑ α, ∑ β, |trail C (S.c.dist z.1 z'.1) α β - (Real.sin S.θ ^ 2 * ((fr z.2)ᵀ * fr z'.2) α β + Real.cos S.θ ^ 2 * trail S.P.B (S.c.dist z.1 z'.1) α β)|

/-- Its average. -/
def dev (E : Finset (Fin M)) (C : Fin (k + 1) → Mat r) : ℝ := S.av E 2 fun _ z => S.off C (z 0) (z 1)

variable [MeasurableSpace r] [MeasurableSingletonClass r] {E : Finset (Fin M)} {i : Fin M} (hi : i ∉ E) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

/-- One row and its version on the tree. -/
abbrev rung : Rung S.Marks k (Fin M → Y) Y (St N r) r (fun z => spare z = true) := S.P.rung (X := X) (N := N) S.θ S.h S.h0 S.hm S.l S.V S.hV S.hl S.x E i hi C hC

theorem pick_meas (i : Fin M) (y₀ : Y) : Measurable (Rig.others i y₀) := mute_meas _ _

theorem live_eq (y₀ : Y) : (S.rung hi hC).live (Rig.others i y₀) (fun y => y i) = (S.sys (insert i E)).H S.x :=
  funext fun z => funext fun u => S.P.rung_live S.θ S.h S.h0 S.hm S.l S.V S.hV S.hl S.x hi hC y₀ z u

theorem rest_eq (y₀ : Y) : (S.rung hi hC).rest (Rig.others i y₀) = (S.sys E).H S.x :=
  funext fun z => funext fun u => S.P.rung_rest S.θ S.h S.h0 S.hm S.l S.V S.hV S.hl S.x hi hC y₀ z u

theorem live_av_eq (y₀ : Y) (n : ℕ) (Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ) :
    (S.rung hi hC).live_av S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) (Rig.others i y₀) (fun y => y i) n Φ = S.av (insert i E) n Φ := by
  rw [Rung.live_av, S.live_eq hi hC y₀]; rfl

theorem miss_eq (z z' : S.c.J × St N r) : (S.rung hi hC).miss S.c z z' = S.off C z z' := by
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  change |meet _ (wide _ (Rig.ghost M N r X C α)) (wide _ (Rig.ghost M N r X C β)) - meet _ (wide _ (S.P.row X M S.θ (fr z.2) i α)) (wide _ (S.P.row X M S.θ (fr z'.2) i β))| = _
  rw [wide_meet, wide_meet, Rig.ghost_meet, Rig.row_meet]

include S in
theorem label : Nonempty Y := S.ν.nonempty_of_neZero

theorem miss_av (y₀ : Y) : ((S.rung hi hC).live_av S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) (Rig.others i y₀) (fun y => y i) 2 fun _ z => (S.rung hi hC).miss S.c (z 0) (z 1)) =
    S.dev (insert i E) C := by
  rw [S.live_av_eq hi hC y₀, dev]
  simp only [S.miss_eq hi hC]

include hi hC in
/-- **Adding a row.** -/
theorem row_free : |S.level (insert i E) - (S.level E + cellOf S.ν s S.h fun α l β => C l α β)| ≤ 4 * (S.h.L ^ 2 * (Real.exp (8 * S.h.b) * S.dev (insert i E) C)) := by
  obtain ⟨y₀⟩ := S.label
  have a := (S.rung hi hC).row_free (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) (σ₂ := S.ν) S.c (pick_meas i y₀) (measurable_pi_apply i) (Stir.top S.c) S.h0 (measurePreserving_eval (fun _ : Fin M => S.ν) i)
  rw [S.miss_av hi hC y₀, S.live_eq hi hC y₀, S.rest_eq hi hC y₀,
    (S.rung hi hC).cell_eq S.h0 (Rig.seat_inj (M := M) (N := N) (X := X) S.l) (h := S.h) (C := fun α l β => C l α β) (fun _ => rfl) rfl
      fun x z => S.P.rung_feed S.θ S.h S.h0 S.hm S.l S.V S.hV S.hl S.x hi hC x z] at a
  exact a

/-- **Averages for two sets of rows.** -/
theorem compare {n : ℕ} {Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ} (mΦ : Measurable (Function.uncurry Φ)) {K : ℝ} (hK : ∀ ω z, |Φ ω z| ≤ K) (h0 : ∀ ω z, 0 ≤ Φ ω z)
    (E : Finset (Fin M)) (i : Fin M) :
    S.av E n Φ ≤ Real.exp (2 * n * S.h.b) * S.av (insert i E) n Φ ∧ S.av (insert i E) n Φ ≤ Real.exp (2 * n * S.h.b) * S.av E n Φ := by
  obtain ⟨y₀⟩ := S.label
  by_cases hi : i ∈ E
  · rw [Finset.insert_eq_of_mem hi]
    have p : 0 ≤ S.av E n Φ := integral_nonneg fun ω => integral_nonneg fun z => h0 ω z
    have q : 1 ≤ Real.exp (2 * n * S.h.b) := Real.one_le_exp (mul_nonneg (by positivity) S.h.b0)
    exact ⟨le_mul_of_one_le_left p q, le_mul_of_one_le_left p q⟩
  · have a := (S.rung hi S.P.full).compare (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) S.c (pick_meas i y₀) (measurable_pi_apply i) mΦ hK h0
    rw [S.live_av_eq hi S.P.full y₀, S.rest_eq hi S.P.full y₀] at a
    exact a

include hC in
/-- **A test of one row.** -/
theorem row_test {n : ℕ} (a b : Fin n) (hin : i ∈ E) {G : (Fin n → S.c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁)
    (inv : ∀ π : Equiv.Perm S.c.J, (∀ i j, S.c.dist (π i) (π j) = S.c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (Fin n → St N r) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) (g₁ g₂ : Gauge Y r) :
    |S.av E n (fun ω z => G (fun i => (z i).1) * F (fun i => (z i).2) * (g₁.q (ω.1.1 i) (S.input i ω (z a)) * g₂.q (ω.1.1 i) (S.input i ω (z b)))) -
      S.av E n fun _ z => G (fun i => (z i).1) * F (fun i => (z i).2) * meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => g₁.q y x * g₂.q y x') (S.c.dist (z a).1 (z b).1)| ≤
      16 * n * (n + 1) * (C₁ * C₂ * ((S.h.L + (2 * g₁.R + 4 * g₁.R ^ 2) + (2 * g₂.R + 4 * g₂.R ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C))) := by
  obtain ⟨y₀⟩ := S.label
  have hi : i ∉ E.erase i := Finset.notMem_erase i E
  obtain ⟨σ₁, pσ, hp⟩ := Rig.rung_split (M := M) (i := i) y₀ S.ν
  have t := (S.rung hi hC).row_all (σ := Measure.pi fun _ : Fin M => S.ν) (ρ := S.ρ) (σ₁ := σ₁) (σ₂ := S.ν) S.c (pick_meas i y₀) (measurable_pi_apply i) (Stir.top S.c) S.h0 hp a b hG inv mF hF g₁ g₂
  rw [S.miss_av hi hC y₀, S.live_av_eq hi hC y₀, S.live_av_eq hi hC y₀, Finset.insert_erase hin] at t
  have e (d : ℕ) := (S.rung hi hC).mean_eq (ν := S.ν) S.h0 (Rig.seat_inj (M := M) (N := N) (X := X) S.l) (h := S.h) (C := fun α l β => C l α β) (fun _ => rfl) rfl
      (fun x z => S.P.rung_feed S.θ S.h S.h0 S.hm S.l S.V S.hV S.hl S.x hi hC x z) (g := fun y x x' => g₁.q y x * g₂.q y x')
      ((g₁.q_meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul (g₂.q_meas.comp (measurable_fst.prodMk measurable_snd.snd))) d
  simp only [e] at t
  exact t
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Rung.compare
#print axioms Projection.Gibbs.Scene.row_free
#print axioms Projection.Gibbs.Scene.compare
#print axioms Projection.Gibbs.Scene.row_test
