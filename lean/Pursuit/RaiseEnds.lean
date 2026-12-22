import Pursuit.Raise
/-! **The two ends of the exchange.** At the start the system is the one in dimension `N` next to a
Gaussian integral over the new coordinate. At the end it is the system in dimension `N + 1` with a law
of the frame that the invariant law dominates. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- Two groups of independent coordinates. -/
theorem draw_two {ι ι₁ ι₂ : Type} [Fintype ι] [Fintype ι₁] [Fintype ι₂] {e₁ : ι₁ → ι} {e₂ : ι₂ → ι} (h : Function.Injective (Sum.elim e₁ e₂)) :
    MeasurePreserving (fun x : ι → ℝ => (fun q => x (e₁ q), fun q => x (e₂ q))) (gauss ι) ((gauss ι₁).prod (gauss ι₂)) := by
  have a := draw_sub (μ := gaussianReal 0 1) h
  have b := measurePreserving_sumPiEquivProdPi (X := fun _ : ι₁ ⊕ ι₂ => ℝ) fun _ => gaussianReal 0 1
  exact b.comp a

namespace Raise
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {N m n : ℕ} {Y : Type} [MeasurableSpace Y] (S : Raise r s N m n Y) [Nonempty (St N r)] [Nonempty (St (N + 1) r)]

/-- The marks of the smaller system. -/
def low (_ : Raise r s N m n Y) : Bench m (Fin N) r (Rig.Slots N (list r s n)) → S.Marks
  | .inl p => .inl (p.1, .inr p.2)
  | .inr (.inl β) => .inr (.inl β)
  | .inr (.inr p) => .inr (.inr (.inr (.inl p)))

/-- The marks of the new coordinate. -/
def fresh (_ : Raise r s N m n Y) (β : r) : S.Marks := .inr (.inr (.inr (.inr β)))

/-- The marks of the larger system. -/
def high (_ : Raise r s N m n Y) : Bench m (Fin (N + 1)) r (Rig.Slots (N + 1) (list r s (n + 1))) → S.Marks
  | .inl p => .inl (p.1, .inl p.2)
  | .inr (.inl β) => .inr (.inl β)
  | .inr (.inr p) => .inr (.inr (.inl p))

theorem low_inj : Function.Injective (Sum.elim (S.low S) (S.fresh S)) := by
  intro p q e
  rcases p with (⟨i, a⟩ | β | p) | β <;> rcases q with (⟨i', a'⟩ | β' | q) | β' <;> simp [low, fresh] at e ⊢
  all_goals tauto

theorem high_inj : Function.Injective (S.high S) := by
  intro p q e
  rcases p with ⟨i, a⟩ | β | p <;> rcases q with ⟨i', a'⟩ | β' | q <;> simp [high] at e ⊢
  all_goals tauto

variable (c : Bush (gauss S.Marks) k s) (c₀ : Bush (gauss (Bench m (Fin N) r (Rig.Slots N (list r s n)))) k s) (c₁ : Bush (gauss (Bench m (Fin (N + 1)) r (Rig.Slots (N + 1) (list r s (n + 1))))) k s)

/-- **The system in dimension `N`.** -/
def small₀ : Band r s m (Fin N) (Rig.Slots N (list r s n)) Y (St N r) := rowband (l := list r s n) (w := wts r s S.g n) S.h S.h0 S.hm (wts_nonneg S.g0) (fun j : Fin n => S.x j) m c₀ S.σ₀ S.ν
/-- **The system in dimension `N + 1`.** -/
def large₁ : Band r s m (Fin (N + 1)) (Rig.Slots (N + 1) (list r s (n + 1))) Y (St (N + 1) r) := rowband (l := list r s (n + 1)) (w := wts r s S.g' (n + 1)) S.h S.h0 S.hm (wts_nonneg S.gg) (fun j : Fin (n + 1) => S.x j) m c₁ S.σ₁ S.ν

/-- The energy at the end. -/
theorem end_H (z : ((Fin m → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (t : S.T) :
    ((S.hoist c).band (Real.pi / 2)).H Finset.univ z t = (S.large₁ c₁).H Finset.univ ((z.1.1, fun q => z.1.2 (S.high S q)), fun i q => z.2 i (S.high S q)) (S.top t) := by
  set m₀ : Coef S.Marks k := Fin.cons z.1.2 z.2 with hm₀
  have b : (S.large₁ c₁).H Finset.univ ((z.1.1, fun q => z.1.2 (S.high S q)), fun i q => z.2 i (S.high S q)) (S.top t) =
      (S.large₁ c₁).en Finset.univ z.1.1 (fun l q => m₀ l (S.high S q)) (S.top t) := by
    rw [hm₀, cons_pull]; rfl
  rw [b]
  change (S.hoist c).tide (Real.pi / 2) (fun l x => m₀ l (.inr (.inr x))) t + ∑ i, S.h.f (z.1.1 i) (fun α => pair (stripe i α ((S.hoist c).mix (Real.pi / 2) t)) m₀) =
    pair (S.pTop t) (fun l p => m₀ l (.inr (.inr (.inl p)))) + ∑ i, S.h.f (z.1.1 i) fun α => pair (stripe i α (fr (S.top t))) fun l q => m₀ l (S.high S q)
  congr 1
  · rw [Hoist.tide, Real.sin_pi_div_two, Real.cos_pi_div_two, Hoist.f1, coupled_pair, coupled_pair, pair_zero_left, pair_zero_left]
    have e : (S.hoist c).pV t = S.pTop t := rfl
    rw [e]; ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    funext α
    rw [stripe_pair, stripe_pair, Fintype.sum_sum_type]
    simp only [Hoist.mix, Real.sin_pi_div_two, Real.cos_pi_div_two, one_smul, zero_smul, add_zero, Hoist.up, of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero]
    rfl

/-- The energy at the start. -/
theorem start_H (z : ((Fin m → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (t : S.T) :
    ((S.hoist c).band 0).H Finset.univ z t = twin ((S.small₀ c₀).H Finset.univ) (lode S.A S.Q S.R)
      (((z.1.1, fun q => z.1.2 (S.low S q)), fun β => z.1.2 (S.fresh S β)), fun i => (fun q => z.2 i (S.low S q), fun β => z.2 i (S.fresh S β))) (S.bot t, t.2) := by
  set m₀ : Coef S.Marks k := Fin.cons z.1.2 z.2 with hm₀
  have b : (S.small₀ c₀).H Finset.univ ((z.1.1, fun q => z.1.2 (S.low S q)), fun i q => z.2 i (S.low S q)) (S.bot t) =
      (S.small₀ c₀).en Finset.univ z.1.1 (fun l q => m₀ l (S.low S q)) (S.bot t) := by
    rw [hm₀, cons_pull]; rfl
  have b' : lode S.A S.Q S.R (fun β => z.1.2 (S.fresh S β), fun i β => z.2 i (S.fresh S β)) t.2 =
      pair (beamer S.A (snug S.R t.2)) (fun l β => m₀ l (S.fresh S β)) - bilin (snug S.R t.2) S.Q (snug S.R t.2) / 2 := by
    rw [hm₀, cons_pull]; rfl
  change _ = (S.small₀ c₀).H Finset.univ ((z.1.1, fun q => z.1.2 (S.low S q)), fun i q => z.2 i (S.low S q)) (S.bot t) + lode S.A S.Q S.R (fun β => z.1.2 (S.fresh S β), fun i β => z.2 i (S.fresh S β)) t.2
  rw [b, b']
  change (S.hoist c).tide 0 (fun l x => m₀ l (.inr (.inr x))) t + ∑ i, S.h.f (z.1.1 i) (fun α => pair (stripe i α ((S.hoist c).mix 0 t)) m₀) =
    (pair (S.pBot t) (fun l p => m₀ l (.inr (.inr (.inr (.inl p))))) + ∑ i, S.h.f (z.1.1 i) fun α => pair (stripe i α (fr (S.bot t))) fun l q => m₀ l (S.low S q)) + _
  have e1 : (S.hoist c).tide 0 (fun l x => m₀ l (.inr (.inr x))) t = pair (S.pBot t) (fun l p => m₀ l (.inr (.inr (.inr (.inl p))))) +
      (pair (beamer S.A (snug S.R t.2)) (fun l β => m₀ l (S.fresh S β)) - bilin (snug S.R t.2) S.Q (snug S.R t.2) / 2) := by
    rw [Hoist.tide, Real.sin_zero, Real.cos_zero, Hoist.f0, coupled_pair, coupled_pair, pair_zero_left]
    change -(bilin (snug S.R t.2) S.Q (snug S.R t.2) / 2) + (_ + 1 * (0 + (pair (S.pBot t) (fun l p => m₀ l (.inr (.inr (.inr (.inl p))))) + pair (beamer S.A (snug S.R t.2)) (fun l β => m₀ l (S.fresh S β))))) + _ = _
    ring
  have e2 (i : Fin m) (α : r) : pair (stripe i α ((S.hoist c).mix 0 t)) m₀ = pair (stripe i α (fr (S.bot t))) fun l q => m₀ l (S.low S q) := by
    rw [stripe_pair, stripe_pair, Fintype.sum_sum_type]
    simp only [Hoist.mix, Real.sin_zero, Real.cos_zero, one_smul, zero_smul, zero_add, Hoist.dn, of_apply, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero]
    rfl
  simp only [e1, e2]
  ring

section laws
variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [MeasurableSpace (Matrix (Fin (N + 1)) r ℝ)] [BorelSpace (Matrix (Fin (N + 1)) r ℝ)]

/-- The law of the smaller frame and the new coordinate. -/
theorem bot_law (inv : Rotation.Invariant (S.σ₀.map fr)) : MeasurePreserving (fun t : S.T => (S.bot t, t.2)) S.law (S.σ₀.prod (boxed r S.R)) := by
  have a := cond_isProbabilityMeasure S.hT
  have b := boxed_prob S.hR
  have l := cast_law S.N0 S.δ0 (by linarith [S.δ1]) inv S.hT
  have l' : MeasurePreserving (fun G => cast (S.keep G)) (ProbabilityTheory.cond (gauss (Fin N × r)) {G | gram G ∈ tight N S.δ}) S.σ₀ := by
    refine ⟨cast_meas.comp S.keep_meas, ?_⟩
    rw [← l.map_eq]
    refine Measure.map_congr ?_
    have q : ∀ᵐ G ∂ProbabilityTheory.cond (gauss (Fin N × r)) {G | gram G ∈ tight N S.δ}, G ∈ {G : Fin N × r → ℝ | gram G ∈ tight N S.δ} := ae_cond_mem S.good_meas
    exact q.mono fun G h => by simp only [S.keep_in h]
  exact l'.prod (MeasurePreserving.id (boxed r S.R))

/-- The probability of the event for the arrays and the new coordinate. -/
def odds : ℝ := (gauss (Fin N × r)).real {G | gram G ∈ tight N S.δ} * (gauss r).real (cube r S.R)

theorem odds_pos : 0 < S.odds := mul_pos (ENNReal.toReal_pos S.hT (measure_ne_top _ _)) (ENNReal.toReal_pos S.hR (measure_ne_top _ _))

/-- **The law of the larger frame is dominated.** -/
theorem top_below (inv : Rotation.Invariant (S.σ₁.map fr)) {f : St (N + 1) r → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ u, f u ∂S.law.map S.top ≤ ENNReal.ofReal S.odds⁻¹ * ∫⁻ u, f u ∂S.σ₁ := by
  set A : Set (Fin N × r → ℝ) := {G | gram G ∈ tight N S.δ} with hA
  set B : Set (r → ℝ) := cube r S.R with hB
  have mA : MeasurableSet A := S.good_meas
  have mB : MeasurableSet B := cube_meas S.R
  have e : S.law = ENNReal.ofReal S.odds⁻¹ • ((gauss (Fin N × r)).prod (gauss r)).restrict (A ×ˢ B) := by
    have o : ENNReal.ofReal S.odds⁻¹ = (gauss (Fin N × r) A)⁻¹ * (gauss r B)⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos S.odds_pos, odds, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, ofReal_measureReal, ENNReal.mul_inv (.inl S.hT) (.inr S.hR)]
    rw [law, boxed, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul, o]
  rw [lintegral_map mf S.top_measurable, e, lintegral_smul_measure, smul_eq_mul]
  refine mul_le_mul_right ?_ _
  have g : ∀ p ∈ A ×ˢ B, S.top p = cast (glue p) := fun p hp => by rw [top, both, S.keep_in hp.1, snug_in hp.2]
  rw [setLIntegral_congr_fun (mA.prod mB) fun p hp => congrArg f (g p hp)]
  refine glue_below inv (fun p hp => ?_) mf
  have := S.pd₁ p
  rwa [both, S.keep_in hp.1, snug_in hp.2] at this
end laws

theorem marks_low : MeasurePreserving (fun x : S.Marks → ℝ => ((fun q => x (S.low S q)), fun β => x (S.fresh S β))) (gauss S.Marks) ((gauss (Bench m (Fin N) r (Rig.Slots N (list r s n)))).prod (gauss r)) := draw_two (S.low_inj)

theorem rows_low : MeasurePreserving (fun p : (Fin m → Y) × (S.Marks → ℝ) => ((p.1, fun q => p.2 (S.low S q)), fun β => p.2 (S.fresh S β)))
    ((Measure.pi fun _ => S.ν).prod (gauss S.Marks)) (((Measure.pi fun _ => S.ν).prod (gauss (Bench m (Fin N) r (Rig.Slots N (list r s n))))).prod (gauss r)) := by
  have a := (MeasurePreserving.id (Measure.pi fun _ : Fin m => S.ν)).prod S.marks_low
  have b := (measurePreserving_prodAssoc (Measure.pi fun _ : Fin m => S.ν) (gauss (Bench m (Fin N) r (Rig.Slots N (list r s n)))) (gauss r)).symm
  exact b.comp a
end Raise
end Projection.Gibbs
#print axioms Projection.Gibbs.Raise.end_H
#print axioms Projection.Gibbs.Raise.start_H
#print axioms Projection.Gibbs.Raise.bot_law
#print axioms Projection.Gibbs.Raise.top_below
#print axioms Projection.Gibbs.Raise.rows_low
