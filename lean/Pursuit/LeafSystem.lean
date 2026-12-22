import Pursuit.LeafDisorder
/-! From constructor-generated tree data to an explicit System.
D is the bare tree. Y is the single shared seed refreshing the marks.
X picks a leaf by old masses and V is the terminal seed. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade
open Projection.Replica

structure Model (c : ℝ) where
  P : Type
  A : Type
  B : Type
  J : Type
  V : Type
  [p : MeasurableSpace P]
  [a : MeasurableSpace A]
  [b : MeasurableSpace B]
  [j : MeasurableSpace J]
  [v : MeasurableSpace V]
  [ps : StandardBorelSpace P]
  [aspace : StandardBorelSpace A]
  [bs : StandardBorelSpace B]
  [js : StandardBorelSpace J]
  [np : Nonempty P]
  [na : Nonempty A]
  [nj : Nonempty J]
  [cj : Countable J]
  ν : Measure V
  [pn : IsProbabilityMeasure ν]
  initial : Measure P
  [pr : IsProbabilityMeasure initial]
  t : ℝ
  d : Family P A B t
  w : J → B → ℝ
  f : J → (P × A) × V → ℝ
  grown : Grown ν c d w f

attribute [instance] Model.p Model.a Model.b Model.j Model.v Model.ps Model.aspace Model.bs Model.js
  Model.np Model.na Model.nj Model.cj Model.pn Model.pr

namespace Model
variable {c : ℝ} (m : Model c)

def prob (b : m.B) (i : m.J) := m.w i b / m.d.mass b

theorem exists_pick : Nonempty (Draw m.d.bare m.prob) := by
  apply draw_exists fun i => (m.grown.valid.m i).div m.d.moments.meas
  filter_upwards [m.grown.valid.bare,m.d.moments.pos] with b hb he
  refine ⟨fun i => div_nonneg (m.grown.valid.nonneg i b) he.le,?_⟩
  change (∑' i, m.w i b / m.d.mass b) = 1
  rw [tsum_div_const,hb,div_self he.ne']

def draw := Classical.choice m.exists_pick

def refresh : Refresh (m.initial ⊗ₘ m.d.original) m.d.bare (fun z => m.d.forget z.2) :=
  Classical.choice (refresh_exists (m.d.coupled m.initial).1)

def score (z : m.B × I) (u : I × m.V) :=
  m.f (m.draw.pick z.1 u.1) (m.refresh.sample z,u.2)

theorem meas : Measurable (Function.uncurry m.score) := by
  have h : Measurable (Function.uncurry m.f) :=
    measurable_from_prod_countable_right m.grown.valid.mf
  exact h.comp ((m.draw.meas.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((m.refresh.law.measurable.comp measurable_fst).prodMk measurable_snd.snd))

def system : System (Real.exp (-c)) (Real.exp c) where
  D := m.B
  Y := I
  X := I
  V := m.V
  old := m.d.bare
  shared := volume
  seeds := volume
  final := m.ν
  L := fun z u => Real.exp (m.score z u)
  meas := m.meas.exp
  pos := Real.exp_pos _
  bd := fun z u => by
    have h : |m.score z u| ≤ c := m.grown.valid.abs _ _
    exact ⟨Real.exp_le_exp.mpr (abs_le.mp h).1,Real.exp_le_exp.mpr (abs_le.mp h).2⟩

theorem avg (z : m.B × I) :
    m.system.Z z =
    ∑' i, (Measure.map (m.draw.pick z.1) volume).real {i} *
      leafValue m.ν m.f i (m.refresh.sample z) := by
  have h := m.system.measL z
  have hi := weight_int (μ:=m.system.base) h
    (fun x => ⟨m.system.pos.le.trans (m.system.bd z x).1,(m.system.bd z x).2⟩)
  have hm : Measurable (m.draw.pick z.1) := m.draw.meas.comp measurable_prodMk_left
  let e := Measure.map (m.draw.pick z.1) volume
  have : IsProbabilityMeasure e := Measure.isProbabilityMeasure_map hm.aemeasurable
  let F i := leafValue m.ν m.f i (m.refresh.sample z)
  have hf : Measurable F := measurable_of_countable _
  have q : Integrable F e := by
    apply weight_int (u:=Real.exp c) hf
    intro i
    exact ⟨integral_nonneg fun _ => (Real.exp_pos _).le,
      (normalizer_bounds (μ:=m.ν) (Real.exp_pos (-c))
        ((m.grown.valid.mf i).comp (measurable_prodMk_left
          (x:=m.refresh.sample z))).exp
        (fun v => ⟨Real.exp_le_exp.mpr (abs_le.mp (m.grown.valid.abs i _)).1,
          Real.exp_le_exp.mpr (abs_le.mp (m.grown.valid.abs i _)).2⟩)).2⟩
  change (∫ u, m.system.L z u ∂m.system.seeds.prod m.system.final) = _
  erw [integral_prod _ hi]
  exact (integral_map hm.aemeasurable hf.aestronglyMeasurable).symm.trans (integral_countable q)

end Model
end Projection.Cascade
#print axioms Projection.Cascade.Model.exists_pick
#print axioms Projection.Cascade.Model.meas
#print axioms Projection.Cascade.Model.system
#print axioms Projection.Cascade.Model.avg
