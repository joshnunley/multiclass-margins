import Pursuit.CascadeBuild
/-! The root is integrated without reweighting. The old and shifted bare
mass variables need not be independent of each other. They have a single
common reference law independent of the root. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Family
variable {P A B : Type} [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace B] {t : ℝ}
variable (d : Family P A B t) (σ : Measure P) [IsProbabilityMeasure σ]

def shifted (z : P × A) := d.forget (d.relabel z.1 z.2)
def priorMass (z : P × A) := d.mass (d.forget z.2)
def changed (z : P × A) := d.mass (d.shifted z)
def increase (z : P × A) := Real.log (d.weighted z.1 z.2 / d.priorMass z)
def err (z : P × A) := d.increase z - d.energy z.1

theorem root_kernel :
    MeasurePreserving (fiber d.relabel) (σ ⊗ₘ d.original) (σ ⊗ₘ d.tilted) :=
  map_fiber d.mr (Eventually.of_forall fun p => (d.transfer p).transport)

theorem bare_root :
    MeasurePreserving (fun z : P × A => (z.1,d.forget z.2))
      (σ ⊗ₘ d.original) (σ.prod d.bare) ∧
    MeasurePreserving (fun z : P × A => (z.1,d.shifted z))
      (σ ⊗ₘ d.original) (σ.prod d.bare) := by
  rw [← Measure.compProd_const]
  have e := d.measurable.comp (measurable_snd : Measurable (Prod.snd : P × A → A))
  exact ⟨map_fiber (T:=fun _ => d.forget) e (Eventually.of_forall d.old_law),
    (map_fiber (T:=fun _ => d.forget) e (Eventually.of_forall d.new_law)).comp
      (d.root_kernel σ)⟩

theorem coupled :
    MeasurePreserving (fun z : P × A => d.forget z.2) (σ ⊗ₘ d.original) d.bare ∧
    MeasurePreserving d.shifted (σ ⊗ₘ d.original) d.bare := by
  have e : MeasurePreserving Prod.snd (σ.prod d.bare) d.bare :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact ⟨e.comp (d.bare_root σ).1,e.comp (d.bare_root σ).2⟩

theorem change :
    d.err =ᵐ[σ ⊗ₘ d.original] fun z => Real.log (d.changed z) - Real.log (d.priorMass z) := by
  have m := d.coupled σ
  have e : ∀ᵐ z ∂σ ⊗ₘ d.original,
      d.weighted z.1 z.2 = Real.exp (d.energy z.1) * d.changed z :=
    Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun d.mw
      ((d.me.comp measurable_fst).exp.mul (d.moments.meas.comp m.2.measurable)))
      (Eventually.of_forall fun p => (d.transfer p).relation)
  filter_upwards [e,m.1.quasiMeasurePreserving.ae d.moments.pos,
    m.2.quasiMeasurePreserving.ae d.moments.pos] with z he hx hy
  change 0 < d.priorMass z at hx
  change 0 < d.changed z at hy
  rw [err,increase,he,Real.log_div (mul_pos (Real.exp_pos _) hy).ne' hx.ne',
    Real.log_mul (Real.exp_pos _).ne' hy.ne',Real.log_exp]
  ring

omit [IsProbabilityMeasure σ] in
theorem common {T : P × A → B} (h : MeasurePreserving T (σ ⊗ₘ d.original) d.bare)
    (F : B → ℝ) (hm : Measurable F) :
    (∫ z, F (T z) ∂σ ⊗ₘ d.original) = ∫ b, F b ∂d.bare :=
  (integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans (by rw [h.map_eq])

theorem centered :
    MemLp d.err 2 (σ ⊗ₘ d.original) ∧ (∫ z, d.err z ∂σ ⊗ₘ d.original) = 0 := by
  obtain ⟨h₁,h₂⟩ := d.coupled σ
  have i := d.moments.square.comp_measurePreserving h₁
  have j := d.moments.square.comp_measurePreserving h₂
  refine ⟨(j.sub i).ae_eq (d.change σ).symm,?_⟩
  rw [integral_congr_ae (d.change σ)]
  erw [integral_sub (j.integrable (by norm_num)) (i.integrable (by norm_num))]
  exact sub_eq_zero.mpr ((d.common σ h₂ _ d.moments.meas.log).trans
    (d.common σ h₁ _ d.moments.meas.log).symm)

theorem log_value (h : Integrable d.energy σ) :
    (∫ z, d.increase z ∂σ ⊗ₘ d.original) = ∫ p, d.energy p ∂σ := by
  have hp : MeasurePreserving Prod.fst (σ ⊗ₘ d.original) σ :=
    ⟨measurable_fst,Measure.fst_compProd σ _⟩
  have h1 := hp.integrable_comp_of_integrable h
  have e : d.increase = d.err + d.energy ∘ Prod.fst := by
    funext z
    simp [err]
  erw [e,integral_add ((d.centered σ).1.integrable (by norm_num)) h1,
    (d.centered σ).2,zero_add]
  exact (integral_map hp.measurable.aemeasurable d.me.aestronglyMeasurable).symm.trans
    (by rw [hp.map_eq])
end Projection.Cascade.Family
#print axioms Projection.Cascade.Family.root_kernel
#print axioms Projection.Cascade.Family.bare_root
#print axioms Projection.Cascade.Family.change
#print axioms Projection.Cascade.Family.centered
#print axioms Projection.Cascade.Family.log_value
