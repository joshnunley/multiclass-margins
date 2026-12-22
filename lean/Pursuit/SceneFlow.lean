import Pursuit.SceneSwing
/-! **The derivative of the pressure along the interpolation.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

theorem tilted_plus {S : Type} [MeasurableSpace S] (G : Measure S) {f g : S → ℝ} {a : ℝ} (h : ∀ z, g z = f z + a) : G.tilted g = G.tilted f := by
  have e (z) : Real.exp (g z) = Real.exp a * Real.exp (f z) := by rw [← Real.exp_add, h, add_comm]
  unfold Measure.tilted
  simp only [e]
  rw [integral_const_mul]
  congr 1
  funext z
  rw [mul_div_mul_left _ _ (Real.exp_pos a).ne']

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

theorem swing_mean (E : Finset (Fin M)) (θ : ℝ) (n : ℕ) (Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ) :
    (S.swing E).mean S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ n Φ = (S.turn θ).av E n Φ := by
  have e (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) : (S.c.base S.ρ).tilted (S.c.energy ((S.swing E).full θ) ω) = ((S.turn θ).sys E).gibbs S.c S.ρ S.x ω :=
    tilted_plus _ (a := Real.sin θ ^ 2 * (N * S.P.vol / 2)) fun z => by
      simp only [Bush.energy, S.swing_full, ← add_assoc]
  rw [Swing.mean, Scene.av]
  simp only [e]

variable [MeasurableSpace r] [MeasurableSingletonClass r]

theorem swing_level (E : Finset (Fin M)) (θ : ℝ) : (S.swing E).level S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ = (S.turn θ).level E + Real.sin θ ^ 2 * (N * S.P.vol / 2) := by
  have st := ((S.turn θ).sys E).load S.x
  obtain ⟨y, -, hy⟩ := S.c.sway (ρ := S.ρ) (mass1_light (((S.turn θ).sys E).K0 S.x)) st ((Measure.pi fun _ : Fin M => S.ν).prod (gauss S.Marks))
  have ne := Rung.base_ne S.c (ρ := S.ρ)
  have p : ∀ᵐ ω ∂((Measure.pi fun _ : Fin M => S.ν).prod (gauss S.Marks)).prod S.c.μ, S.c.press S.ρ ((S.swing E).full θ) ω = S.c.press S.ρ (((S.turn θ).sys E).H S.x) ω + Real.sin θ ^ 2 * (N * S.P.vol / 2) :=
    hy.mono fun ω h => const_press S.c (S.swing_full E θ) ω (integral_exp_pos h.int)
  have i := (S.c.press_mean (ρ := S.ρ) (mass1_light (((S.turn θ).sys E).K0 S.x)) S.h0 st (Rung.root_mass (σ := Measure.pi fun _ : Fin M => S.ν) (ι := S.Marks) ((S.turn θ).sys E).a (((S.turn θ).sys E).K S.x))).1
  rw [Swing.level, integral_congr_ae p, integral_add i (integrable_const _), integral_const, probReal_univ, one_smul]; rfl

/-- The term of a pair of states: the difference of the overlap from its path against the response, for
all rows, and the linear field against the overlap. -/
def chord (E : Finset (Fin M)) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' : S.c.J × St N r) : ℝ :=
  ∑ i ∈ E, ∑ α, ∑ β, S.h.f1 α (ω.1.1 i) (S.input i ω z) * (((fr z.2)ᵀ * fr z'.2) α β - trail S.P.B (S.c.dist z.1 z'.1) α β) * S.h.f1 β (ω.1.1 i) (S.input i ω z') -
    N * (trail S.P.A (S.c.dist z.1 z'.1) * ((fr z.2)ᵀ * fr z'.2)).trace

theorem swing_jump (E : Finset (Fin M)) (d : ℕ) (u u' : St N r) (i j : Fin M) (α β : r) : (S.swing E).jump d u u' (.inl (i, α)) (.inl (j, β)) = if j = i then ((fr u)ᵀ * fr u') α β - trail S.P.B d α β else 0 := by
  change meet d (wide _ (S.P.row X M (Real.pi / 2) (fr u) i α)) (wide _ (S.P.row X M (Real.pi / 2) (fr u') j β)) - meet d (wide _ (S.P.row X M 0 (fr u) i α)) (wide _ (S.P.row X M 0 (fr u') j β)) = _
  rw [wide_meet, wide_meet]
  split_ifs with h
  · subst h
    rw [Rig.row_meet, Rig.row_meet, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]; ring
  · rw [S.P.row_other _ _ _ (Ne.symm h), S.P.row_other _ _ _ (Ne.symm h), sub_zero]

theorem swing_jump_fld (E : Finset (Fin M)) (d : ℕ) (u u' : St N r) : (S.swing E).jump d u u' (.inr ()) (.inr ()) = -(N * (trail S.P.A d * ((fr u)ᵀ * fr u')).trace) := by
  change meet d 0 0 - meet d (wide _ (S.P.fld X M 0 (fr u))) (wide _ (S.P.fld X M 0 (fr u'))) = _
  rw [wide_meet, Rig.fld_meet, meet_zero d fun l x => by simp, Real.cos_zero]; ring

theorem swing_jump_l (E : Finset (Fin M)) (d : ℕ) (u u' : St N r) (p : Fin M × r) (q : Unit) : (S.swing E).jump d u u' (.inl p) (.inr q) = 0 := by
  change meet d (wide _ (S.P.row X M (Real.pi / 2) (fr u) p.1 p.2)) 0 - meet d (wide _ (S.P.row X M 0 (fr u) p.1 p.2)) (wide _ (S.P.fld X M 0 (fr u'))) = _
  rw [wide_meet, Rig.row_fld, meet_zero d fun l x => by simp, sub_zero]

theorem swing_jump_r (E : Finset (Fin M)) (d : ℕ) (u u' : St N r) (p : Fin M × r) (q : Unit) : (S.swing E).jump d u u' (.inr q) (.inl p) = 0 := by
  change meet d 0 (wide _ (S.P.row X M (Real.pi / 2) (fr u') p.1 p.2)) - meet d (wide _ (S.P.fld X M 0 (fr u))) (wide _ (S.P.row X M 0 (fr u') p.1 p.2)) = _
  rw [wide_meet, meet_comm d (S.P.fld X M 0 (fr u)), Rig.row_fld, meet_zero d fun l x => by simp, sub_zero]

theorem swing_duet (E : Finset (Fin M)) (θ : ℝ) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' : S.c.J × St N r) : (S.swing E).duet S.c θ ω z z' = (S.turn θ).chord E ω z z' := by
  have x (z : S.c.J × St N r) (i : Fin M) : (fun α => (S.swing E).feed θ (.inl (i, α)) z.2 (marks S.c ω z.1)) = (S.turn θ).input i ω z := funext fun α => S.swing_feed E θ z.2 _ i α
  have f (z : S.c.J × St N r) (i : Fin M) (α : r) : (S.swing E).f1 (.inl (i, α)) ω.1.1 (fun α => (S.swing E).feed θ α z.2 (marks S.c ω z.1)) = if i ∈ E then S.h.f1 α (ω.1.1 i) ((S.turn θ).input i ω z) else 0 := by
    change (if i ∈ E then S.h.f1 α (ω.1.1 i) (fun α => (S.swing E).feed θ (.inl (i, α)) z.2 (marks S.c ω z.1)) else 0) = _
    rw [x]
  have g (z : S.c.J × St N r) : (S.swing E).f1 (.inr ()) ω.1.1 (fun α => (S.swing E).feed θ α z.2 (marks S.c ω z.1)) = 1 := rfl
  rw [Swing.duet, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, swing_jump_l, swing_jump_r, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : Unit) = () from rfl, g, g, S.swing_jump_fld, Fintype.sum_prod_type, chord, one_mul, mul_one, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ E), Finset.filter_univ_mem,
    Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬i ∈ E) fun i hi => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun q _ => by rw [f, if_neg (Finset.mem_filter.mp hi).2, zero_mul, zero_mul], add_zero]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun β _ => by rw [S.swing_jump, if_neg hj, mul_zero, zero_mul]) (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [f, f, if_pos hi, if_pos hi, S.swing_jump, if_pos rfl]

theorem swing_solo (E : Finset (Fin M)) (θ : ℝ) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : S.c.J × St N r) : (S.swing E).solo S.c θ ω z = 0 := by
  have d : S.c.dist z.1 z.1 = k := Stir.top S.c z.1
  have j0 (p q : Fin M × r) : (S.swing E).jump k z.2 z.2 (.inl p) (.inl q) = 0 := by
    rw [S.swing_jump, fr_unit, trail_top, S.P.full, sub_self, ite_self]
  have v : (N * (trail S.P.A k * ((fr z.2)ᵀ * fr z.2)).trace : ℝ) = N * S.P.vol := by rw [fr_unit, Matrix.mul_one]; rfl
  have h1 : (S.swing E).duet S.c θ ω z z = -(N * S.P.vol) := by
    rw [S.swing_duet, chord]
    change _ - N * (trail S.P.A (S.c.dist z.1 z.1) * ((fr z.2)ᵀ * fr z.2)).trace = _
    rw [d, v, Finset.sum_eq_zero, zero_sub]
    intro i _
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    rw [fr_unit, trail_top, S.P.full, sub_self, mul_zero, zero_mul]
  have w : (S.swing E).w z.2 = N * S.P.vol / 2 := rfl
  rw [Swing.solo, h1, w, d, Finset.sum_eq_zero]
  · ring
  · intro α _
    refine Finset.sum_eq_zero fun β _ => ?_
    rcases α with p | p <;> rcases β with q | q
    · rw [j0, zero_mul]
    all_goals exact mul_zero _

/-- **The change of the pressure along the interpolation.** -/
theorem slope (E : Finset (Fin M)) : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ * (S.turn θ).av E 2 fun ω z => (S.turn θ).chord E ω (z 0) (z 1)) volume 0 (Real.pi / 2) ∧
    (S.turn (Real.pi / 2)).level E + N * S.P.vol / 2 = (S.turn 0).level E - ∫ θ in (0:ℝ)..(Real.pi / 2), Real.sin θ * Real.cos θ * (S.turn θ).av E 2 fun ω z => (S.turn θ).chord E ω (z 0) (z 1) := by
  have t := (S.swing E).rise S.c (ρ := S.ρ) (σ := Measure.pi fun _ : Fin M => S.ν) S.h0 (by positivity : (0:ℝ) ≤ Real.pi / 2)
  have e (θ : ℝ) : Real.sin θ * Real.cos θ * (S.swing E).flow S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ = -(Real.sin θ * Real.cos θ * (S.turn θ).av E 2 fun ω z => (S.turn θ).chord E ω (z 0) (z 1)) := by
    rw [Swing.flow, S.swing_mean, S.swing_mean]
    simp only [S.swing_solo, S.swing_duet]
    have z : (S.turn θ).av E 1 (fun _ _ => 0) = 0 := by simp [Scene.av, draws]
    rw [z]; ring
  simp only [e, S.swing_level] at t
  rw [intervalIntegral.integral_neg, Real.sin_pi_div_two, Real.sin_zero] at t
  refine ⟨t.1.neg.congr fun θ _ => by simp only [Pi.neg_apply, neg_neg], ?_⟩
  linarith [t.2]
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.slope
