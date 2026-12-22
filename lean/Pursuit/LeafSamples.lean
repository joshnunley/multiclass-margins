import Pursuit.LeafConditional
/-! Joint law of all finite groups of replicas after the same tilt.
The base of 'after' is the bare leaf law times a terminal seed and its
density is exactly the mass-one tilt at that selected leaf. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c)

theorem mass_change :
    ∀ᵐ (z : m.B × I) ∂m.d.bare.prod volume,
      m.system.Z z * m.d.mass z.1 =
        Real.exp (m.d.energy (m.refresh.sample z).1) * m.d.mass (m.d.forget (m.fresh z).2) := by
  have h : ∀ᵐ y ∂m.initial ⊗ₘ m.d.original,
      m.d.weighted y.1 y.2 = Real.exp (m.d.energy y.1) * m.d.mass (m.d.shifted y) :=
    Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun m.d.mw
      ((m.d.me.comp measurable_fst).exp.mul (m.d.moments.meas.comp
        (m.d.coupled m.initial).2.measurable))) (Eventually.of_forall fun p => (m.d.transfer p).relation)
  filter_upwards [m.normalizer,m.refresh.bare,m.refresh.law.quasiMeasurePreserving.ae h]
    with z hn hb he
  change m.d.forget (m.refresh.sample z).2 = z.1 at hb
  rw [Family.priorMass,hb] at hn
  exact hn.trans he

def Conditional {T : Type} (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → T) :=
  ∀ᵐ (z : m.B × I) ∂m.d.bare.prod volume, ∃ π : Equiv.Perm m.J,
    Aligned m.ν m.d m.w m.f ℓ R (m.refresh.sample z) π ∧
    MeasurePreserving (m.reindex z.1 π) (tilt m.system.base (m.system.L z)) (m.after (m.fresh z)) ∧
    ∀ k : ℕ, MeasurePreserving (fun x i => m.reindex z.1 π (x i))
      (copies (tilt m.system.base (m.system.L z)) (Fin k)) (copies (m.after (m.fresh z)) (Fin k))

theorem samples {T : Type} {R : m.J → (m.P × m.A) × m.V → T} {ℓ : m.J → m.J → ℕ}
    (a : Agrees m.ν m.d m.w m.f ℓ R) : m.Conditional ℓ R := by
  have h : MeasurePreserving Prod.fst (m.d.bare.prod (volume : Measure I)) m.d.bare :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have g := (m.d.coupled m.initial).2.comp m.refresh.law
  filter_upwards [m.refresh.law.quasiMeasurePreserving.ae (a.joint m.initial),
    m.refresh.bare,h.quasiMeasurePreserving.ae m.draw.law,
    h.quasiMeasurePreserving.ae m.d.moments.pos,g.quasiMeasurePreserving.ae m.d.moments.pos,
    m.mass_change] with z ha hb hd hp hq hz
  obtain ⟨π,hπ⟩ := ha
  have : IsProbabilityMeasure (tilt m.system.base (m.system.L z)) :=
    tilt_prob m.system.pos (m.system.measL _) (m.system.bd _)
  have e := m.conditional_push hπ hd hb hp hq hz
  exact ⟨π,hπ,e,copy_push e⟩

theorem all_samples :
    MeasurePreserving m.fresh (m.d.bare.prod volume) (m.initial ⊗ₘ m.d.tilted) ∧
    ∃ ℓ, m.Conditional ℓ m.f := by
  obtain ⟨ℓ,a⟩ := m.grown.ancestry
  exact ⟨m.fresh_law,ℓ,m.samples a⟩
end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.mass_change
#print axioms Projection.Cascade.Model.samples
#print axioms Projection.Cascade.Model.all_samples
