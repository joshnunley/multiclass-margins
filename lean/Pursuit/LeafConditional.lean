import Pursuit.LeafNormalize
/-! Conditional equality of the tilted sample laws for any finite
number of replicas, keeping separate seeds on a repeated leaf. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c)

def fresh (z : m.B × I) := retag m.d (m.refresh.sample z)
def post (y : m.P × m.A) (x : m.J × m.V) :=
  Real.exp (m.f x.1 (y,x.2)) / leafValue m.ν m.f x.1 y

def after (y : m.P × m.A) :=
  conditional m.ν (m.prob (m.d.forget y.2)) (m.post y)

def reindex (b : m.B) (π : Equiv.Perm m.J) (u : I × m.V) :=
  (π.symm (m.draw.pick b u.1),u.2)

theorem fresh_law : MeasurePreserving m.fresh (m.d.bare.prod volume)
    (m.initial ⊗ₘ m.d.tilted) :=
  (m.d.root_kernel m.initial).comp m.refresh.law

theorem leaf_pos (y : m.P × m.A) (i : m.J) : 0 < leafValue m.ν m.f i y := by
  have h := (bounded_step m.ν zero_lt_one
    ((m.grown.valid.mf i).comp (measurable_prodMk_left (x:=y)))
    (fun v => m.grown.valid.abs i (y,v))).1.Z_pos
  simpa only [leafValue,Z,Function.comp_apply,one_mul] using h

theorem post_meas (y : m.P × m.A) : Measurable (m.post y) :=
  measurable_from_prod_countable_right fun i =>
    ((m.grown.valid.mf i).comp (measurable_prodMk_left (x:=y))).exp.div_const (leafValue m.ν m.f i y)

theorem conditional_push {T : Type} {R : m.J → (m.P × m.A) × m.V → T} {ℓ : m.J → m.J → ℕ}
    {z : m.B × I} {π : Equiv.Perm m.J}
    (ha : Aligned m.ν m.d m.w m.f ℓ R (m.refresh.sample z) π)
    (hd : ∀ i, (Measure.map (m.draw.pick z.1) volume).real {i} = m.prob z.1 i)
    (hb : m.d.forget (m.refresh.sample z).2 = z.1)
    (hp : 0 < m.d.mass z.1) (hq : 0 < m.d.mass (m.d.forget (m.fresh z).2))
    (hz : m.system.Z z * m.d.mass z.1 =
      Real.exp (m.d.energy (m.refresh.sample z).1) * m.d.mass (m.d.forget (m.fresh z).2)) :
    MeasurePreserving (m.reindex z.1 π) (tilt m.system.base (m.system.L z)) (m.after (m.fresh z)) := by
  let F (x : m.J × m.V) := Real.exp (m.f x.1 (m.fresh z,x.2)) / m.system.Z z
  have mf : Measurable F := measurable_from_prod_countable_right fun i =>
    ((m.grown.valid.mf i).comp measurable_prodMk_left).exp.div_const _
  refine picked (ν:=m.ν) (L:=m.system.L z) (m.draw.meas.comp measurable_prodMk_left)
    hd π (fun i => div_nonneg (m.grown.valid.nonneg _ _) hp.le)
    (fun i => div_nonneg (m.grown.valid.nonneg _ _) hq.le) mf (m.post_meas _) ?_ ?_
  · rintro ⟨u,v⟩
    have e := ha.score (π.symm (m.draw.pick z.1 u)) v
    rw [π.apply_symm_apply] at e
    change Real.exp (m.f _ (retag m.d (m.refresh.sample z),v)) / _ =
      Real.exp (m.f _ (m.refresh.sample z,v)) / m.system.Z z
    rw [e]
    rfl
  · rintro ⟨i,v⟩
    have a := ha.weight i
    have e : leafValue m.ν m.f (π i) (m.refresh.sample z) = leafValue m.ν m.f i (m.fresh z) :=
      integral_congr_ae (Eventually.of_forall fun v => congrArg Real.exp (ha.score i v))
    rw [e,hb] at a
    exact normalized_weight hp hq (m.system.pos.trans_le (m.system.rangeZ z).1)
      (m.leaf_pos _ _) a hz _

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.fresh_law
#print axioms Projection.Cascade.Model.leaf_pos
#print axioms Projection.Cascade.Model.conditional_push
