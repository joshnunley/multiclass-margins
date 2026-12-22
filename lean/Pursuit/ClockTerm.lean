import Pursuit.ClockLaw
/-! The tested three-replica term with the exact multiplication order. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Ω → ℝ} {a q : ℝ → Mat ι} {z : ℝ → ℝ}

def term (g : ℝ →ᵇ ℝ) (z : ℝ → ℝ) (a q : ℝ → Mat ι) (s u v : ℝ) :=
  g (z s) • third a q s u v

theorem bounded (ha : Path a) (hq : Path q) (hz : Score z) (g : ℝ →ᵇ ℝ)
    (hs : Measurable s) (hu : Measurable u) (hv : Measurable v)
    (e : ∀ᵐ w ∂μ, s w ∈ Icc (0:ℝ) 1 ∧ u w ∈ Icc (0:ℝ) 1 ∧ v w ∈ Icc (0:ℝ) 1) :
    StronglyMeasurable (fun w => term g z a q (s w) (u w) (v w)) ∧
    Integrable (fun w => term g z a q (s w) (u w) (v w)) μ := by
  have m : StronglyMeasurable (fun w => term g z a q (s w) (u w) (v w)) :=
    (g.continuous.measurable.comp (hz.meas.comp hs)).stronglyMeasurable.smul
      ((ha.meas.comp_measurable hu).mul ((hq.meas.comp_measurable hv).sub
        ((hq.meas.comp_measurable hu).mul (hq.meas.comp_measurable hs))))
  obtain ⟨A,hA,i⟩ := ha.bound
  obtain ⟨Q,hQ,j⟩ := hq.bound
  refine ⟨m,Integrable.of_bound m.aestronglyMeasurable (‖g‖*(A*(Q+Q*Q))) ?_⟩
  filter_upwards [e] with w hw
  rw [term,third,norm_smul]
  exact mul_le_mul (g.norm_coe_le_norm _) ((norm_mul_le _ _).trans
    (mul_le_mul (i _ hw.2.1) ((norm_sub_le _ _).trans (add_le_add (j _ hw.2.2)
      ((norm_mul_le _ _).trans (mul_le_mul (j _ hw.2.1) (j _ hw.1)
        (norm_nonneg _) hQ)))) (norm_nonneg _) hA)) (norm_nonneg _) (norm_nonneg _)

theorem Triangle.third_law (d : Triangle μ s u v) (ha : Path a) (hq : Path q)
    (hz : Score z) (g : ℝ →ᵇ ℝ) :
    (∫ w, g (z (s w)) • third a q (s w) (u w) (v w) ∂μ) =
      triple (fun s u v => g (z s) • third a q s u v) := by
  let f := term g z a q
  have i := inside.mono fun _ h => Ico_subset_Icc_self h
  have r : MeasurePreserving Prod.fst (uniform.prod uniform) uniform :=
    ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
  have t : MeasurePreserving Prod.snd (uniform.prod uniform) uniform :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  have j : ∀ᵐ x ∂uniform.prod uniform, x.1 ∈ Icc (0:ℝ) 1 ∧ x.2 ∈ Icc (0:ℝ) 1 :=
    (r.quasiMeasurePreserving.ae i).and (t.quasiMeasurePreserving.ae i)
  obtain ⟨m₁,i₁⟩ := bounded ha hq hz g measurable_fst measurable_snd measurable_snd
    (j.mono fun _ h => ⟨h.1,h.2,h.2⟩)
  obtain ⟨m₂,i₂⟩ := bounded ha hq hz g measurable_fst measurable_snd measurable_fst
    (j.mono fun _ h => ⟨h.1,h.2,h.1⟩)
  obtain ⟨m₃,i₃⟩ := bounded ha hq hz g measurable_fst measurable_fst measurable_snd
    (j.mono fun _ h => ⟨h.1,h.1,h.2⟩)
  obtain ⟨m₀,i₀⟩ := bounded ha hq hz g measurable_fst measurable_fst measurable_fst
    (j.mono fun _ h => ⟨h.1,h.1,h.1⟩)
  have p : MeasurableSet {z : ℝ × ℝ | z.2 ≤ z.1} := measurableSet_le measurable_snd measurable_fst
  classical
  apply reconstruct (F:=f) d
  · exact StronglyMeasurable.ite p m₁ m₂
  · exact StronglyMeasurable.ite p stronglyMeasurable_const (m₃.sub m₀)
  · exact Integrable.piecewise (s:={z : ℝ × ℝ | z.2 ≤ z.1}) p i₁.integrableOn i₂.integrableOn
  · exact Integrable.piecewise (s:={z : ℝ × ℝ | z.2 ≤ z.1}) p ((integrable_const (0 : Mat ι) (μ:=uniform.prod uniform)).integrableOn) (i₃.sub i₀).integrableOn
  · exact (bounded ha hq hz g measurable_id measurable_id measurable_id
      (i.mono fun _ h => ⟨h,h,h⟩)).2

end Projection.Clock
#print axioms Projection.Clock.bounded
#print axioms Projection.Clock.Triangle.third_law
