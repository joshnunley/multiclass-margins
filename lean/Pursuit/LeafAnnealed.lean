import Pursuit.LeafReadout
/-! Averaging over all disorders and tilted replicas, any readout of
the common depths and branch observables has the marked-tree law. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c) {T : Type} {k : ℕ}
    (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → T) (F : Reports T k → ℝ)

def seen : m.system.Test k := fun z x =>
  F (m.out ℓ R (m.refresh.sample z) (fun i => (m.draw.pick z.1 (x i).1,(x i).2)))

def observed (y : m.P × m.A) :=
  ∫ x, (∏ i, m.density y (x i)) * F (m.out ℓ R y x) ∂copies m.countBase (Fin k)

theorem permuted {z : m.B × I} {π : Equiv.Perm m.J}
    (a : Aligned m.ν m.d m.w m.f ℓ R (m.refresh.sample z) π) (x : Fin k → I × m.V) :
    m.seen ℓ R F z x =
      F (m.out ℓ R (m.fresh z) (fun i => m.reindex z.1 π (x i))) := by
  unfold seen
  apply congrArg F
  apply Prod.ext
  · funext i j
    have e := a.level (π.symm (m.draw.pick z.1 (x i).1)) (π.symm (m.draw.pick z.1 (x j).1))
    rw [π.apply_symm_apply,π.apply_symm_apply] at e
    exact e
  · funext i
    have e := a.read (π.symm (m.draw.pick z.1 (x i).1)) (x i).2
    rw [π.apply_symm_apply] at e
    exact e

variable [MeasurableSpace T]

theorem observed_meas (hR : ∀ i, Measurable (R i)) (hF : Measurable F) :
    Measurable (m.observed ℓ R F) := by
  have d (i : Fin k) := m.density_meas.comp
    (measurable_fst.prodMk ((measurable_pi_apply i).comp
      (measurable_snd : Measurable (Prod.snd : (m.P × m.A) × (Fin k → m.J × m.V) → _))))
  have h := (Finset.measurable_prod Finset.univ (fun i _ => d i)).mul
    (hF.comp (m.out_meas ℓ hR))
  exact h.stronglyMeasurable.integral_prod_right.measurable

theorem annealed (a : Agrees m.ν m.d m.w m.f ℓ R)
    (hR : ∀ i, Measurable (R i)) (hF : Measurable F) :
    Gibbs m.system (m.seen ℓ R F) =
    ∫ y, m.observed ℓ R F y ∂m.initial ⊗ₘ m.d.tilted := by
  have e := (integral_map (μ:=m.d.bare.prod (volume : Measure I)) m.fresh_law.measurable.aemeasurable
    (m.observed_meas ℓ R F hR hF).aestronglyMeasurable).symm
  rw [m.fresh_law.map_eq] at e
  refine Eq.trans (integral_congr_ae ?_) e
  have g := (m.d.coupled m.initial).2.comp m.refresh.law
  filter_upwards [m.samples a,g.quasiMeasurePreserving.ae m.d.moments.pos] with z hz hy
  obtain ⟨π,hπ,h,hk⟩ := hz
  have law : IsProbabilityMeasure (tilt m.system.base (m.system.L z)) :=
    tilt_prob m.system.pos (m.system.measL _) (m.system.bd _)
  have : IsProbabilityMeasure (m.after (m.fresh z)) := by
    rw [←h.map_eq]
    exact @Measure.isProbabilityMeasure_map _ _ _ _ _ law _ h.measurable.aemeasurable
  have b := m.after_eq (y:=m.fresh z) hy
  let H (x : Fin k → m.J × m.V) := F (m.out ℓ R (m.fresh z) x)
  have mh : Measurable H := (hF.comp (m.out_meas ℓ hR)).comp measurable_prodMk_left
  have p := (integral_map (μ:=copies (tilt m.system.base (m.system.L z)) (Fin k)) (hk k).measurable.aemeasurable mh.aestronglyMeasurable).symm
  rw [(hk k).map_eq] at p
  refine (integral_congr_ae (Eventually.of_forall (m.permuted ℓ R F hπ))).trans (p.trans ?_)
  exact iid_mean (m.density_meas.comp measurable_prodMk_left) b.1 b.2 k H

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.permuted
#print axioms Projection.Cascade.Model.observed_meas
#print axioms Projection.Cascade.Model.annealed
