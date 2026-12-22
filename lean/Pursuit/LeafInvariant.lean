import Pursuit.LeafMarginal
/-! The tilted distribution of the entire depth array is the
unweighted depth array on the original bare tree. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c) (ℓ : m.J → m.J → ℕ) {k : ℕ}

abbrev Depths (k : ℕ) := Fin k → Fin k → ℕ
def array (x : Fin k → m.J) : Depths k := fun i j => ℓ (x i) (x j)

variable (F : Depths k → ℝ)

def depthTest : m.system.Test k := fun z x =>
  F (m.array ℓ (fun i => m.draw.pick z.1 (x i).1))

def bareAt (b : m.B) :=
  ∫ x, F (m.array ℓ (fun i => m.draw.pick b (x i))) ∂copies volume (Fin k)

def bareMean := ∫ b, m.bareAt ℓ F b ∂m.d.bare

theorem bareAt_meas : Measurable (m.bareAt ℓ F) := by
  have e : Measurable (fun z : m.B × (Fin k → I) => fun i => m.draw.pick z.1 (z.2 i)) :=
    measurable_pi_lambda _ fun i => m.draw.meas.comp
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have a := (measurable_of_countable (fun x => F (m.array ℓ x))).comp e
  exact a.stronglyMeasurable.integral_prod_right'.measurable

theorem bareAt_eq (b : m.B) :
    m.bareAt ℓ F b = ∫ x, F (m.array ℓ x) ∂copies (m.picks b) (Fin k) := by
  have h := copy_push (show MeasurePreserving (m.draw.pick b) volume (m.picks b)
    from ⟨m.pick_meas b,rfl⟩) k
  exact (integral_map h.measurable.aemeasurable (measurable_of_countable
    (fun x => F (m.array ℓ x))).aestronglyMeasurable).symm.trans (by rw [h.map_eq])

theorem invariant (a : Agrees m.ν m.d m.w m.f ℓ m.f) :
    Gibbs m.system (m.depthTest ℓ F) = m.bareMean ℓ F := by
  let B (z : m.B × I) := m.d.forget (m.fresh z).2
  have g : MeasurePreserving B (m.d.bare.prod volume) m.d.bare :=
    (m.d.coupled m.initial).2.comp m.refresh.law
  have e := (integral_map (μ:=m.d.bare.prod volume) g.measurable.aemeasurable
    (m.bareAt_meas ℓ F).aestronglyMeasurable).symm
  rw [g.map_eq] at e
  refine Eq.trans (integral_congr_ae ?_) e
  filter_upwards [m.samples a,g.quasiMeasurePreserving.ae m.draw.law] with z hz hd
  obtain ⟨π,hπ,h,_⟩ := hz
  have r := (m.marginal (y:=m.fresh z) hd).comp h
  have : IsProbabilityMeasure (tilt m.system.base (m.system.L z)) :=
    tilt_prob m.system.pos (m.system.measL _) (m.system.bd _)
  have p := copy_push (X:=m.system.Seed) (μ:=tilt m.system.base (m.system.L z)) r k
  have he := (integral_map (μ:=copies (tilt m.system.base (m.system.L z)) (Fin k))
    p.measurable.aemeasurable (measurable_of_countable
      (fun x => F (m.array ℓ x))).aestronglyMeasurable).symm
  erw [p.map_eq] at he
  refine Eq.trans (integral_congr_ae ?_) (he.trans (m.bareAt_eq ℓ F (B z)).symm)
  filter_upwards with x
  unfold depthTest
  apply congrArg F
  funext i j
  have r' := hπ.level (π.symm (m.draw.pick z.1 (x i).1)) (π.symm (m.draw.pick z.1 (x j).1))
  rw [π.apply_symm_apply,π.apply_symm_apply] at r'
  exact r'

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.bareAt_meas
#print axioms Projection.Cascade.Model.bareAt_eq
#print axioms Projection.Cascade.Model.invariant
