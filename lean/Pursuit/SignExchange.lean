import Pursuit.SignAttachment
/-! Average the constructor-derived identity and remove the finite
trial hypothesis. This still requires a realization of the independent
sign attachments before and after tilting. -/
open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Projection.Clock.Sign
variable {c x s t : ℝ} {a : Tree c} {l : Level a x}

theorem Attachment.average (d : Attachment l s t) (ht : t ≠ 0) {n : ℕ} (i : Fin n)
    {A : Set (Square n)} (hA : MeasurableSet A) :
    (∫ z, l.obs i A z * l.reweight n t z ∂(base a.μ 0).prod (inputs n)) =
    ∫ z, l.obs i A z ∂(base a.μ (t*s)).prod (inputs n) := by
  have p := d.before.comp d.m.refresh.law
  have q := d.after.comp d.m.fresh_law
  have m := ((l.obs_meas i hA).mul (l.weight_meas (n:=n) t)).stronglyMeasurable.integral_prod_right' (ν:=inputs n)
  have k : Integrable (l.obs i A) ((base a.μ (t*s)).prod (inputs n)) :=
    Integrable.of_bound (l.obs_meas i hA).aestronglyMeasurable 1 (Eventually.of_forall
      fun z => by simpa [Real.norm_eq_abs] using l.obs_bd i A z)
  rw [integral_prod _ (l.integrable t i hA),integral_prod _ k]
  refine (transport p m.measurable).symm.trans ((integral_congr_ae (d.equality ht i A)).trans ?_)
  exact transport q (l.obs_meas i hA).stronglyMeasurable.integral_prod_right'.measurable

def Attached (l : Level a x) (s : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → Nonempty (Attachment l s t)

theorem Attached.exchange (h : Attached l s) : l.exchange s := by
  intro n i A hA
  filter_upwards [h] with t ht
  by_cases v : t = 0
  · simp [v,Level.reweight]
  exact (ht v).some.average v i hA

def Tree.marked (a : Tree c) (ν : Measure ℝ) : Prop := ∀ y,
  ((∀ i j, y ≤ a.d i j) ∧ ν.real (Ici y) = 1) ∨
  ((∀ i j, a.d i j < y) ∧ ν.real (Ici y) = 0) ∨
  ∃ e : Level a y, Attached e (1 - ν.real (Ici y))

theorem Tree.marked_gg {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : a.marked ν) :
    GG (samples a.μ) a.array ν c := by
  apply Tree.gg
  intro y
  rcases h y with r|r|⟨e,r⟩
  · exact Or.inl r
  · exact Or.inr (Or.inl r)
  exact Or.inr (Or.inr ⟨e,r.exchange⟩)

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Attachment.average
#print axioms Projection.Clock.Sign.Attached.exchange
#print axioms Projection.Clock.Sign.Tree.marked_gg
