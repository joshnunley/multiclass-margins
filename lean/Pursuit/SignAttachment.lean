import Pursuit.SignPaths
/-! A model built from the cascade constructors. Its original and
post-change *disorders* admit a bare tree and the level signs as an
independent product. Neither replica GG nor any sampled law is a field. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Projection.Clock.Sign
open Projection.Replica Projection.Cascade
variable {c x s t : ℝ} {a : Tree c} {l : Sign.Level a x}

def Fits (l : Sign.Level a x) (t : ℝ) (m : Model |t|) (path : m.J → a.J)
    (attach : m.P × m.A → a.B × Coins) (y : m.P × m.A) :=
  MeasurePreserving path (m.picks (m.d.forget y.2)) (a.picks (attach y)) ∧
  ∀ j v, m.f j (y,v) = t * l.mark (attach y) (path j)

structure Attachment (l : Sign.Level a x) (s t : ℝ) where
  m : Model |t|
  path : m.J → a.J
  depth : m.J → m.J → ℕ
  decoder : ℕ → ℝ
  same : ∀ j k, a.d (path j) (path k) = decoder (depth j k)
  agree : Agrees m.ν m.d m.w m.f depth m.f
  attach : m.P × m.A → a.B × Coins
  before : MeasurePreserving attach (m.initial ⊗ₘ m.d.original) (base a.μ 0)
  after : MeasurePreserving attach (m.initial ⊗ₘ m.d.tilted) (base a.μ (t*s))
  init : ∀ᵐ y ∂m.initial ⊗ₘ m.d.original, Fits l t m path attach y
  post : ∀ᵐ y ∂m.initial ⊗ₘ m.d.tilted, Fits l t m path attach y

namespace Attachment
variable (d : Attachment l s t)
def pre (z : d.m.B × I) := d.attach (d.m.refresh.sample z)
def next (z : d.m.B × I) := d.attach (d.m.fresh z)

theorem equality (ht : t ≠ 0) {n : ℕ} (i : Fin n) (A : Set (Square n)) :
    ∀ᵐ z ∂d.m.d.bare.prod (volume : Measure I),
      (∫ r, l.obs i A (d.pre z,r) * l.reweight n t (d.pre z,r) ∂inputs n) =
        ∫ r, l.obs i A (d.next z,r) ∂inputs n := by
  have g := (d.m.d.coupled d.m.initial).2.comp d.m.refresh.law
  filter_upwards [d.m.samples d.agree,d.m.refresh.law.quasiMeasurePreserving.ae d.init,
    d.m.fresh_law.quasiMeasurePreserving.ae d.post,d.m.refresh.bare,
    g.quasiMeasurePreserving.ae d.m.draw.law] with z hz p q hb he
  obtain ⟨π,hπ,h,_⟩ := hz
  have r := p.1
  change d.m.d.forget (d.m.refresh.sample z).2 = z.1 at hb
  rw [hb] at r
  have b : MeasurePreserving (fun u : I × d.m.V => d.m.draw.pick z.1 u.1) d.m.system.base
      (d.m.picks z.1) :=
    (show MeasurePreserving (d.m.draw.pick z.1) volume (d.m.picks z.1) from
      ⟨d.m.pick_meas _,rfl⟩).comp (show MeasurePreserving Prod.fst
        ((volume : Measure I).prod d.m.ν) volume from
        ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩)
  have e := tilt_map (r.comp b) (measurable_of_countable (l.weight t (d.pre z)))
    (L:=d.m.system.L z) (fun u => congrArg Real.exp (p.2 (d.m.draw.pick z.1 u.1) u.2))
  have f := q.1.comp ((d.m.marginal (y:=d.m.fresh z) he).comp h)
  have pr : IsProbabilityMeasure (tilt d.m.system.base (d.m.system.L z)) :=
    tilt_prob d.m.system.pos (d.m.system.measL _) (d.m.system.bd _)
  refine compare (ρ:=tilt d.m.system.base (d.m.system.L z)) e f ?_ ?_ i A
  · intro u v
    have k := hπ.level (π.symm (d.m.draw.pick z.1 u.1)) (π.symm (d.m.draw.pick z.1 v.1))
    rw [π.apply_symm_apply,π.apply_symm_apply] at k
    exact (d.same _ _).trans ((congrArg d.decoder k).trans (d.same _ _).symm)
  intro u
  have k := hπ.score (π.symm (d.m.draw.pick z.1 u.1)) u.2
  rw [π.apply_symm_apply] at k
  apply mul_left_cancel₀ ht
  exact (p.2 _ _).symm.trans (k.trans (q.2 _ _))

end Attachment
end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Attachment.equality
