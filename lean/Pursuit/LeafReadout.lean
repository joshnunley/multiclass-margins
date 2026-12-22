import Pursuit.DensityCopies
/-! A finite ordered sample is read by the matrix of shared depths
and one arbitrary measurable branch observable for each replica. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c) {T : Type} [MeasurableSpace T]

def density (y : m.P × m.A) (x : m.J × m.V) :=
  m.prob (m.d.forget y.2) x.1 * m.post y x

theorem density_meas : Measurable (Function.uncurry m.density) := by
  have f : Measurable (Function.uncurry m.f) :=
    measurable_from_prod_countable_right m.grown.valid.mf
  have w : Measurable (Function.uncurry m.w) :=
    measurable_from_prod_countable_right m.grown.valid.m
  have a : Measurable (Function.uncurry (leafValue m.ν m.f)) :=
    measurable_from_prod_countable_right fun i => leafValue_meas (m.grown.valid.mf i)
  have b := m.d.measurable.comp (measurable_fst.snd :
    Measurable (fun z : (m.P × m.A) × m.J × m.V => z.1.2))
  exact ((w.comp (measurable_snd.fst.prodMk b)).div (m.d.moments.meas.comp b)).mul
    ((f.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).exp.div
      (a.comp (measurable_snd.fst.prodMk measurable_fst)))

abbrev countBase := (Measure.count : Measure m.J).prod m.ν

theorem after_eq {y : m.P × m.A} (hy : 0 < m.d.mass (m.d.forget y.2)) :
    (∀ x, 0 ≤ m.density y x) ∧
    m.after y = m.countBase.withDensity (fun x => ENNReal.ofReal (m.density y x)) := by
  have hp (i) : 0 ≤ m.prob (m.d.forget y.2) i :=
    div_nonneg (m.grown.valid.nonneg _ _) hy.le
  refine ⟨fun x => mul_nonneg (hp _) (div_nonneg (Real.exp_pos _).le (m.leaf_pos _ _).le),?_⟩
  unfold after conditional baseCount
  have mh : Measurable (fun x : m.J × m.V => ENNReal.ofReal (m.prob (m.d.forget y.2) x.1)) :=
    ((measurable_of_countable (m.prob (m.d.forget y.2))).comp measurable_fst).ennreal_ofReal
  rw [←withDensity_mul _ mh (m.post_meas y).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards with z
  rw [Pi.mul_apply,density,ENNReal.ofReal_mul (hp _)]

abbrev Reports (T : Type) (k : ℕ) := (Fin k → Fin k → ℕ) × (Fin k → T)

def out {k : ℕ} (ℓ : m.J → m.J → ℕ) (R : m.J → (m.P × m.A) × m.V → T)
    (y : m.P × m.A) (x : Fin k → m.J × m.V) : Reports T k :=
  ((fun i j => ℓ (x i).1 (x j).1),fun i => R (x i).1 (y,(x i).2))

theorem out_meas {k : ℕ} (ℓ : m.J → m.J → ℕ)
    {R : m.J → (m.P × m.A) × m.V → T} (hR : ∀ i, Measurable (R i)) :
    Measurable (Function.uncurry (m.out (k:=k) ℓ R)) := by
  have h : Measurable (Function.uncurry R) := measurable_from_prod_countable_right hR
  have d : Measurable (Function.uncurry ℓ) := measurable_of_countable _
  have a (i : Fin k) := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : (m.P × m.A) × (Fin k → m.J × m.V) → _))
  exact (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    d.comp ((a i).fst.prodMk (a j).fst)).prodMk (measurable_pi_lambda _ fun i =>
    h.comp ((a i).fst.prodMk (measurable_fst.prodMk (a i).snd)))

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.density_meas
#print axioms Projection.Cascade.Model.after_eq
#print axioms Projection.Cascade.Model.out_meas
