import Pursuit.LeafSystem
/-! The normalizing integral of the replica system is the ratio of the
two tree totals. No realization, integrability or reweighting assumptions
are needed beyond constructor data and bounded measurable row scores. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval Topology
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c)

theorem normalizer :
    ∀ᵐ (z : m.B × I) ∂m.d.bare.prod (volume : Measure I),
      m.system.Z z * m.d.priorMass (m.refresh.sample z) =
        m.d.weighted (m.refresh.sample z).1 (m.refresh.sample z).2 := by
  have h : MeasurePreserving Prod.fst (m.d.bare.prod (volume : Measure I)) m.d.bare :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  filter_upwards [m.refresh.law.quasiMeasurePreserving.ae (m.grown.old m.initial),
    m.refresh.bare,h.quasiMeasurePreserving.ae m.draw.law,
    h.quasiMeasurePreserving.ae m.d.moments.pos] with z hz hb hp hn
  change m.d.forget (m.refresh.sample z).2 = z.1 at hb
  change (∑' i, m.w i (m.d.forget (m.refresh.sample z).2) * leafValue m.ν m.f i (m.refresh.sample z)) = _ at hz
  change 0 < m.d.mass z.1 at hn
  erw [m.avg z,Family.priorMass,← hz,hb,← tsum_mul_right]
  apply tsum_congr
  intro i
  rw [hp,prob,mul_right_comm,div_mul_cancel₀ _ hn.ne']

def reference : Reference m.system where
  P := m.P
  A := m.A
  B := m.B
  t := m.t
  d := m.d
  «σ» := m.initial
  integrable := m.grown.integrable m.initial
  sample := m.refresh.sample
  law := m.refresh.law
  weighted := m.normalizer

def phi := ∫ p, m.d.energy p ∂m.initial

theorem exact_value : logChange m.system = m.phi := m.reference.value

theorem log_int : Integrable (fun z => Real.log (m.system.Z z)) m.system.noise := by
  apply Integrable.of_bound m.system.measZ.log.aestronglyMeasurable c
  refine Eventually.of_forall fun z => ?_
  have h := m.system.rangeZ z
  have a := Real.log_le_log m.system.pos h.1
  have b := Real.log_le_log (m.system.pos.trans_le h.1) h.2
  rw [Real.log_exp] at a b
  exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨a,b⟩

theorem inserted_value {a : ℕ → System (Real.exp (-c)) (Real.exp c)}
    (v : ℕ → Model c) {φ : ℝ}
    (h : ∀ k, Comparison (a:=a) (b:=fun n => (v n).system) (fun n => (a n).unitTest)
      (fun n => (v n).system.unitTest) k)
    (ht : Tendsto (fun n => (v n).phi) atTop (𝓝 φ)) :
    Tendsto (fun n => logChange (a n)) atTop (𝓝 φ) :=
  row_value (fun n => (v n).reference) h ht

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.normalizer
#print axioms Projection.Cascade.Model.reference
#print axioms Projection.Cascade.Model.exact_value
#print axioms Projection.Cascade.Model.log_int
#print axioms Projection.Cascade.Model.inserted_value
