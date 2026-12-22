import Pursuit.RaiseEnds
/-! **The change of the mean log normalizer from dimension `N` to `N + 1`.** It is at least the mean
value at the root of the Gaussian integral over the new coordinate, up to the error of the exchange
and the logarithm of the probability of the event for the arrays. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Law

section split
variable {X X₁ X₂ P P₁ P₂ U U₁ U₂ : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P₁] [MeasurableSpace P₂] [MeasurableSpace U₁] [MeasurableSpace U₂]
  {κ : Measure X} [IsProbabilityMeasure κ] {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  {σ : Measure P} [IsProbabilityMeasure σ] {σ₁ : Measure P₁} {σ₂ : Measure P₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {ρ₁ : Measure U₁} {ρ₂ : Measure U₂} [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂] {k : ℕ} {s : Fin k → ℝ}
  {b : X → ℝ} {a : P → ℝ} {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {a₁ : P₁ → ℝ} {a₂ : P₂ → ℝ} {H : P × (Fin k → X) → U → ℝ} {H₁ : P₁ × (Fin k → X₁) → U₁ → ℝ} {H₂ : P₂ × (Fin k → X₂) → U₂ → ℝ}
  {π : X → X₁ × X₂} {u : P → P₁ × P₂} {τ : U → U₁ × U₂}
  (hπ : MeasurePreserving π κ (κ₁.prod κ₂)) (hu : MeasurePreserving u σ (σ₁.prod σ₂)) (hτ : MeasurePreserving τ ρ (ρ₁.prod ρ₂)) (l₁ : Load b₁ a₁ H₁) (l₂ : Load b₂ a₂ H₂)
  (e : ∀ z v, H z v = twin H₁ H₂ (u z.1, fun i => π (z.2 i)) (τ v))

include hπ hu hτ l₁ l₂ e in
/-- **The mean log normalizer of an energy that splits.** -/
theorem Bush.split_level (c : Bush κ k s) (c₁ : Bush κ₁ k s) (hb : Light κ b) (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (hs : ∀ i, 0 < s i) (h : Load b a H) (ha : Integrable a σ) (ha₁ : Integrable a₁ σ₁) (ha₂ : Integrable a₂ σ₂) :
    ∫ ω, c.press ρ H ω ∂σ.prod c.μ - c.lift = (∫ ω, c₁.press ρ₁ H₁ ω ∂σ₁.prod c₁.μ - c₁.lift) + ∫ p, root κ₂ s ρ₂ H₂ p ∂σ₂ := by
  have i1 := root_int (ρ := ρ₁) hb₁ hs l₁ ha₁
  have i2 := root_int (ρ := ρ₂) hb₂ hs l₂ ha₂
  have w (p : P) : root κ s ρ H p = root κ₁ s ρ₁ H₁ (u p).1 + root κ₂ s ρ₂ H₂ (u p).2 := by
    rw [root_swap hπ hu hτ (twin_load l₁ l₂) e (hb₁.both hb₂) hs p, root_twin hb₁ hb₂ hs l₁ l₂]
  have j1 : Integrable (fun p : P₁ × P₂ => root κ₁ s ρ₁ H₁ p.1) (σ₁.prod σ₂) := i1.comp_fst σ₂
  have j2 : Integrable (fun p : P₁ × P₂ => root κ₂ s ρ₂ H₂ p.2) (σ₁.prod σ₂) := i2.comp_snd σ₁
  have j := integral_map (μ := σ) hu.measurable.aemeasurable (f := fun p : P₁ × P₂ => root κ₁ s ρ₁ H₁ p.1 + root κ₂ s ρ₂ H₂ p.2) (by rw [hu.map_eq]; exact (j1.add j2).aestronglyMeasurable)
  rw [hu.map_eq] at j
  rw [(c.press_mean hb hs h ha).2, (c₁.press_mean hb₁ hs l₁ ha₁).2, add_sub_cancel_right, add_sub_cancel_right]
  simp only [w]
  rw [← j, integral_add j1 j2, integral_fun_fst (f := root κ₁ s ρ₁ H₁), integral_fun_snd (f := root κ₂ s ρ₂ H₂)]
  simp

include hπ hu hτ l₁ l₂ e in
/-- **Averages over the first part.** -/
theorem Bush.split_two (c : Bush κ k s) (c₁ : Bush κ₁ k s) (hb : Light κ b) (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Load b a H)
    {Ψ : ℕ → U₁ × U₁ → ℝ} (mΨ : ∀ d, Measurable (Ψ d)) {B : ℝ} (hΨ : ∀ d q, |Ψ d q| ≤ B) :
    draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => Ψ (c.dist (z 0).1 (z 1).1) ((τ (z 0).2).1, (τ (z 1).2).1)) =
      draws (σ₁.prod c₁.μ) (fun ω => (c₁.base ρ₁).tilted (c₁.energy H₁ ω)) 2 fun _ z => Ψ (c₁.dist (z 0).1 (z 1).1) ((z 0).2, (z 1).2) := by
  have mt : Measurable fun v : U × U => ((τ v.1).1, (τ v.2).1) := (hτ.measurable.comp measurable_fst).fst.prodMk (hτ.measurable.comp measurable_snd).fst
  have mp : Measurable fun v : (U₁ × U₂) × (U₁ × U₂) => (v.1.1, v.2.1) := measurable_fst.fst.prodMk measurable_snd.fst
  rw [c.two_draw (σ := σ) (ρ := ρ) hb h0 h1 hm h (Ψ := fun d v => Ψ d ((τ v.1).1, (τ v.2).1)) (fun d => (mΨ d).comp mt) (B := B) fun d q => hΨ d _,
    c₁.two_draw (σ := σ₁) (ρ := ρ₁) hb₁ h0 h1 hm l₁ mΨ hΨ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have p := pair_swap hπ hu hτ (twin_load l₁ l₂) e (hb₁.both hb₂) h0 h (passed s x)
  have mf : Measurable fun q : ((P₁ × P₂) × ((Fin k → X₁ × X₂) × (Fin k → X₁ × X₂))) × ((U₁ × U₂) × (U₁ × U₂)) => Ψ (passed s x) (q.2.1.1, q.2.2.1) := ((mΨ _).comp mp).comp measurable_snd
  exact (pair_pull p mf).trans (pair_twin hb₁ hb₂ h0 l₁ l₂ _ (mΨ _))
end split

section gaps
variable {r : Type} [Fintype r] [DecidableEq r] {k N : ℕ}

/-- The distance of the overlap of two frames from a path. -/
def gapOf (C : Fin (k + 1) → Mat r) (d : ℕ) (v : St N r × St N r) : ℝ := ∑ α, ∑ β, |trail C d α β - ((fr v.1)ᵀ * fr v.2) α β|

theorem gapOf_meas (C : Fin (k + 1) → Mat r) (d : ℕ) : Measurable (gapOf (N := N) C d) := Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => by
  have : Measurable fun v : St N r × St N r => ((fr v.1)ᵀ * fr v.2) α β := by
    simp only [mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun a _ => ((fr_meas a α).comp measurable_fst).mul ((fr_meas a β).comp measurable_snd)
  exact (measurable_const.sub this).abs

theorem gapOf_le [MeasurableSpace r] [MeasurableSingletonClass r] {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (d : ℕ) (v : St N r × St N r) : |gapOf C d v| ≤ Fintype.card r * (Fintype.card r * 2) := by
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  exact size1_le (A := of fun α β => trail C d α β - ((fr v.1)ᵀ * fr v.2) α β) fun α β => (abs_sub _ _).trans ((add_le_add (Scene.trail_entry hC _ α β) (cross_entry (fr_unit _) (fr_unit _) α β)).trans (by norm_num))
end gaps

namespace Raise
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {N m n : ℕ} {Y : Type} [MeasurableSpace Y] (S : Raise r s N m n Y) [Nonempty (St N r)] [Nonempty (St (N + 1) r)]
  (c : Bush (gauss S.Marks) k s) (c₀ : Bush (gauss (Bench m (Fin N) r (Rig.Slots N (list r s n)))) k s) (c₁ : Bush (gauss (Bench m (Fin (N + 1)) r (Rig.Slots (N + 1) (list r s (n + 1))))) k s)
  [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [MeasurableSpace (Matrix (Fin (N + 1)) r ℝ)] [BorelSpace (Matrix (Fin (N + 1)) r ℝ)]

/-- The gain from the new coordinate. -/
def gain : ℝ := ∫ y, root (gauss r) s (boxed r S.R) (lode S.A S.Q S.R) y ∂gauss r

theorem lode_ok : Light (gauss r) (fun x => lodeK S.A S.R * mass1 x) ∧ Integrable (fun y : r → ℝ => S.R ^ 2 * size1 S.Q + lodeK S.A S.R * mass1 y) (gauss r) :=
  ⟨mass1_light (lodeK_nonneg S.A S.R0), (integrable_const _).add (mass1_int.const_mul _)⟩

/-- **The start.** -/
theorem start_level (inv : Rotation.Invariant (S.σ₀.map fr)) : ((S.hoist c).band 0).level Finset.univ - c.lift = ((S.small₀ c₀).level Finset.univ - c₀.lift) + S.gain := by
  have b := boxed_prob S.hR
  exact Bush.split_level S.marks_low S.rows_low (S.bot_law inv) ((S.small₀ c₀).load Finset.univ) (lode_load S.A S.Q S.R0) (S.start_H c c₀) c c₀
    (mass1_light ((S.hoist c).band 0).K0) (mass1_light (S.small₀ c₀).K0) S.lode_ok.1 S.h0 (((S.hoist c).band 0).load Finset.univ) (Scene.band_int _ _) (Scene.band_int _ _) S.lode_ok.2

theorem start_off (C : Fin (k + 1) → Mat r) (z z' : c.J × S.T) : ((S.hoist c).band 0).off C z z' = gapOf C (c.dist z.1 z'.1) (S.bot z.2, S.bot z'.2) := by
  have q : ((S.hoist c).mix 0 z.2)ᵀ * (S.hoist c).mix 0 z'.2 = (fr (S.bot z.2))ᵀ * fr (S.bot z'.2) := by
    rw [Hoist.mix_mul, Real.sin_zero, Real.cos_zero, one_pow, one_smul, zero_pow two_ne_zero, zero_smul, zero_add]; rfl
  change ∑ α, ∑ β, |trail C (c.dist z.1 z'.1) α β - (((S.hoist c).mix 0 z.2)ᵀ * (S.hoist c).mix 0 z'.2) α β| = _
  rw [q]; rfl

/-- The distances from a path at the start. -/
theorem start_dev (inv : Rotation.Invariant (S.σ₀.map fr)) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) : ((S.hoist c).band 0).dev Finset.univ C = (S.small₀ c₀).dev Finset.univ C := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have b := boxed_prob S.hR
  have mΨ := gapOf_meas (N := N) C
  have hΨ := gapOf_le (N := N) hC
  have e := Bush.split_two S.marks_low S.rows_low (S.bot_law inv) ((S.small₀ c₀).load Finset.univ) (lode_load S.A S.Q S.R0) (S.start_H c c₀) c c₀
    (mass1_light ((S.hoist c).band 0).K0) (mass1_light (S.small₀ c₀).K0) S.lode_ok.1 S.h0 S.h1 S.hm (((S.hoist c).band 0).load Finset.univ) mΨ hΨ
  have o' : (fun (_ : ((Fin m → Y) × (S.Marks → ℝ)) × c.A) (z : Fin 2 → c.J × S.T) => ((S.hoist c).band 0).off C (z 0) (z 1)) = fun _ z => gapOf C (c.dist (z 0).1 (z 1).1) (S.bot (z 0).2, S.bot (z 1).2) :=
    funext fun _ => funext fun z => S.start_off c C _ _
  have a : ((S.hoist c).band 0).dev Finset.univ C = draws (((Measure.pi fun _ : Fin m => S.ν).prod (gauss S.Marks)).prod c.μ) (fun ω => (c.base S.law).tilted (c.energy (((S.hoist c).band 0).H Finset.univ) ω)) 2
      fun _ z => gapOf C (c.dist (z 0).1 (z 1).1) (S.bot (z 0).2, S.bot (z 1).2) := by
    rw [← o']; rfl
  rw [a]
  exact e

/-- **The end.** -/
theorem end_level (inv : Rotation.Invariant (S.σ₁.map fr)) : ((S.hoist c).band (Real.pi / 2)).level Finset.univ - c.lift ≤ ((S.large₁ c₁).level Finset.univ - c₁.lift) - Real.log S.odds := by
  have pr : IsProbabilityMeasure (S.law.map S.top) := Measure.isProbabilityMeasure_map S.top_measurable.aemeasurable
  have mp : MeasurePreserving S.top S.law (S.law.map S.top) := ⟨S.top_measurable, rfl⟩
  have q := Bush.swap_level (draw_sub (μ := gaussianReal 0 1) S.high_inj) ((MeasurePreserving.id (Measure.pi fun _ : Fin m => S.ν)).prod (draw_sub (μ := gaussianReal 0 1) S.high_inj)) mp ((S.large₁ c₁).load Finset.univ) (S.end_H c c₁) c c₁
    (mass1_light ((S.hoist c).band (Real.pi / 2)).K0) (mass1_light (S.large₁ c₁).K0) S.h0 (((S.hoist c).band (Real.pi / 2)).load Finset.univ) (Scene.band_int _ _) (Scene.band_int _ _)
  have d := Bush.level_below c₁ (mass1_light (S.large₁ c₁).K0) S.h0 ((S.large₁ c₁).load Finset.univ) (Scene.band_int (S.large₁ c₁) Finset.univ) (ρ₁ := S.σ₁) (ρ' := S.law.map S.top) (inv_pos.mpr S.odds_pos) fun f mf => S.top_below inv mf
  rw [Real.log_inv] at d
  have q' : ((S.hoist c).band (Real.pi / 2)).level Finset.univ - c.lift = ∫ ω, c₁.press (S.law.map S.top) ((S.large₁ c₁).H Finset.univ) ω ∂((Measure.pi fun _ : Fin m => S.ν).prod (gauss (Bench m (Fin (N + 1)) r (Rig.Slots (N + 1) (list r s (n + 1)))))).prod c₁.μ - c₁.lift := q
  have d' : ∫ ω, c₁.press (S.law.map S.top) ((S.large₁ c₁).H Finset.univ) ω ∂((Measure.pi fun _ : Fin m => S.ν).prod (gauss (Bench m (Fin (N + 1)) r (Rig.Slots (N + 1) (list r s (n + 1)))))).prod c₁.μ ≤ (S.large₁ c₁).level Finset.univ + -Real.log S.odds := d
  rw [q']; linarith

/-- The error of the exchange. -/
def loss (t : Sharp S.h) (b δ' D : ℝ) : ℝ :=
  (S.hoist c).toil t (m / N) S.η S.ε b δ' ((S.hoist c).slip N S.η) ((S.hoist c).boost (m / N) S.η S.ε b * (D + (S.hoist c).slip N S.η) + (S.hoist c).slip N S.η) * (Real.pi / 2)

/-- **The change from dimension `N` to `N + 1`.** -/
theorem step (inv₀ : Rotation.Invariant (S.σ₀.map fr)) (inv₁ : Rotation.Invariant (S.σ₁.map fr)) (t : Sharp S.h) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) {b δ' : ℝ} (b0 : 0 ≤ b)
    (hb : ∀ d ≤ k, ∀ α β, |trail S.A d α β| ≤ b)
    (hδ : ∫ x, size1 (((m / N : ℝ)) • hatOf S.ν s S.h (fun α l β => C l α β) (passed s x) - trail S.A (passed s x)) ∂uniform ≤ δ')
    (hQ : ∀ α β, S.Q α β = trail S.A k α β - ((∫ x, (trail S.A (passed s x) * trail C (passed s x)) α β ∂uniform) + ∫ x, (trail C (passed s x) * trail S.A (passed s x)) α β ∂uniform) / 2) :
    ((S.small₀ c₀).level Finset.univ - c₀.lift) + S.gain + Real.log S.odds - S.loss c t b δ' ((S.small₀ c₀).dev Finset.univ C) ≤ (S.large₁ c₁).level Finset.univ - c₁.lift := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have card : ((Finset.univ : Finset (Fin m)).card : ℝ) = m := by rw [Finset.card_univ, Fintype.card_fin]
  have h := (S.near c hb).level_le S.h1 S.hm t hC Finset.univ (δ := δ') b0 (by rw [card]; exact hδ) hQ
  rw [card, S.start_dev c c₀ inv₀ hC] at h
  have a := S.start_level c c₀ inv₀
  have e := S.end_level c c₁ inv₁
  have l := (abs_le.mp h).1
  rw [loss]
  linarith
end Raise
end Projection.Gibbs
#print axioms Projection.Gibbs.Raise.start_level
#print axioms Projection.Gibbs.Raise.start_dev
#print axioms Projection.Gibbs.Raise.end_level
#print axioms Projection.Gibbs.Raise.step
