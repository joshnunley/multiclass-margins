import Pursuit.SwayMean
import Pursuit.GroveBoth
/-! **One tree for all mark spaces.** The marks of a tree can be mapped to a factor of the mark space.
The masses do not change, so bounds on them do not depend on the mark space. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X X' X'' : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace X''] {κ : Measure X} {κ' : Measure X'} {κ'' : Measure X''}

/-- **The tree with the marks mapped to a factor.** -/
def Bush.push [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : Bush κ' k s where
  A := c.A
  B := c.B
  J := c.J
  t := c.t
  cap := c.cap
  top := c.top
  μ := c.μ
  ν := c.ν
  forget := c.forget
  proj := c.proj
  w := c.w
  wm := c.wm
  w0 := c.w0
  mass := c.mass
  moments := c.moments
  total := c.total
  dist := c.dist
  path := c.path
  br j a i := (e (c.br j a i)).1
  brm j := measurable_pi_lambda _ fun i => (e.measurable.comp ((measurable_pi_apply i).comp (c.brm j))).fst
  share i j a l h := by rw [c.share i j a l h]
  shape := c.shape
  run {b} hb {P} _ a f hf := by
    have hπ : MeasurePreserving (fun x => (e x).1) κ κ' := measurePreserving_fst.comp he
    have pκ : IsProbabilityMeasure κ := by rw [← (he.symm e).map_eq]; exact Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable
    obtain ⟨d, h1, h2, h3, h4, h5, h6, ⟨E, h7, h8, h9⟩, h10, h11⟩ := c.run (hb.comp hπ) (hf.comp hπ.measurable)
    refine ⟨d, h1, h2, h3, h4, h5.trans (value_comp hb hπ k s hs hf), h6, ⟨E, h7, h8, fun z hz => ?_⟩, fun h => h10 fun z => h _, Twofold.comp hb hπ hs hf h11.1, Allfold.comp hb hπ hs hf h11.2⟩
    obtain ⟨π, q⟩ := h9 z hz
    exact ⟨π, q.level, fun i v => by
      have := q.read i v
      simp only [Prod.mk.injEq] at this ⊢
      exact ⟨this.1, funext fun l => by rw [this.2]⟩, q.score, q.weight⟩
  grow {T} _ φ hφ := by
    let Φ : Field X T := ((φ.prod (Field.zero κ'' Unit)).carry e.symm).pull (τ := fun t : T => (t, ())) (measurable_id.prodMk measurable_const)
    have hP : Φ.P = κ := by
      change (φ.P.prod κ'').map e.symm = κ
      rw [hφ]; exact (he.symm e).map_eq
    obtain ⟨ψ, h⟩ := c.grow Φ hP
    refine ⟨ψ, h.law, fun a u => ?_, fun u => ?_, h.fix, fun ε u a j i => ?_⟩
    · rw [h.g]
      exact Finset.sum_congr rfl fun i _ => add_zero _
    · rw [h.size]
      exact Finset.sum_congr rfl fun i _ => add_zero _
    · have := h.move ε u a j i
      rw [this]
      split_ifs
      · change (e (e.symm (φ.move ε (u.2 i) (e.symm.symm (c.br j a i)).1, _))).1 = _
        rw [e.apply_symm_apply]; rfl
      · rfl

theorem Bush.push_noise [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : (c.push hs e he).noise = c.noise := rfl

theorem Bush.push_lift [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ''] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (c : Bush κ k s) (e : X ≃ᵐ X' × X'')
    (he : MeasurePreserving e κ (κ'.prod κ'')) : (c.push hs e he).lift = c.lift := rfl
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.push
