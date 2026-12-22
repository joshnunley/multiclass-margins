import Pursuit.Knob
/-! **The end of the interpolation with only the marks it needs.** For the original rows, a perturbed
system with rows in an initial segment has the same mean log normalizer, without the mean log mass of
the tree, and the same distance of the overlaps from a path, as the system with only these rows and
the marks of the perturbations. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ}

/-- The first rows. -/
def front {m M : ℕ} (h : m ≤ M) : Finset (Fin M) := Finset.univ.map (Fin.castLEEmb h)

theorem front_mem {m M : ℕ} (h : m ≤ M) (i : Fin M) : i ∈ front h ↔ (i:ℕ) < m := by
  simp only [front, Finset.mem_map, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj⟩ => by rw [← hj]; exact j.2, fun hi => ⟨⟨i, hi⟩, Fin.ext rfl⟩⟩

theorem front_card {m M : ℕ} (h : m ≤ M) : (front h).card = m := by rw [front, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem front_succ {m M : ℕ} (h : m + 1 ≤ M) : front h = insert (⟨m, h⟩ : Fin M) (front (Nat.le_of_succ_le h)) ∧ (⟨m, h⟩ : Fin M) ∉ front (Nat.le_of_succ_le h) := by
  constructor
  · ext i
    rw [Finset.mem_insert, front_mem, front_mem, Fin.ext_iff]
    simp only
    omega
  · rw [front_mem]; simp

/-- The marks of a leaf, seen by a part of them. -/
theorem cons_pull {ι ι' : Type} (e : ι' → ι) (a : ι → ℝ) (b : Fin k → ι → ℝ) : (fun l q => (Fin.cons a b : Coef ι k) l (e q)) = (Fin.cons (fun q => a (e q)) fun i q => b i (e q) : Coef ι' k) := by
  funext l q
  refine Fin.cases ?_ (fun i => ?_) l <;> simp

namespace Scene
variable {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J] (S : Scene r s M N X Y J)

/-- The weights of the kernels. -/
def wt (j : J) : ℝ := S.V j / peak s (S.l j)

theorem wt_nonneg (j : J) : 0 ≤ S.wt j := div_nonneg (S.hV j).le (S.hl j).le

/-- The marks that are used. -/
def used {m : ℕ} (h : m ≤ M) : Bench m (Fin N) r (Rig.Slots N S.l) → S.Marks
  | .inl p => .inl (.inl (Fin.castLE h p.1, p.2))
  | .inr (.inl β) => .inl (.inr (.inr (.inr (.inl β))))
  | .inr (.inr p) => .inr p

theorem used_inj {m : ℕ} (h : m ≤ M) : Function.Injective (S.used h) := by
  intro p q e
  rcases p with ⟨i, a⟩ | β | p <;> rcases q with ⟨i', a'⟩ | β' | q <;> simp [used, Fin.ext_iff] at e ⊢
  all_goals tauto

/-- The perturbations as one form. -/
theorem knob_pair (E : Finset (Fin M)) (u : St N r) (m : Coef S.Marks k) : ∑ j, S.x j * pair ((S.sys E).t j u) m = pair (knob s S.l S.wt S.x u) fun l p => m l (.inr p) := by
  have e (j : J) : pair ((S.sys E).t j u) m = ∑ i : Fin (k + 1), ∑ p : Rig.Slots N S.l, (if p.1 = j then √(S.wt j * step s (trees (S.l j)) i) * vec fr (S.l p.1) u p.2 else 0) * m i (.inr p) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Fintype.sum_sum_type _).trans ?_
    have z : ∑ x : Site M N r X, (S.sys E).t j u i (.inl x) * m i (.inl x) = 0 := Finset.sum_eq_zero fun x _ => zero_mul _
    exact (congrArg (· + _) z).trans (zero_add _)
  calc ∑ j, S.x j * pair ((S.sys E).t j u) m = ∑ j, ∑ i : Fin (k + 1), ∑ p : Rig.Slots N S.l, S.x j * ((if p.1 = j then √(S.wt j * step s (trees (S.l j)) i) * vec fr (S.l p.1) u p.2 else 0) * m i (.inr p)) :=
        Finset.sum_congr rfl fun j _ => by rw [e, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j, ∑ p : Rig.Slots N S.l, S.x j * ((if p.1 = j then √(S.wt j * step s (trees (S.l j)) i) * vec fr (S.l p.1) u p.2 else 0) * m i (.inr p)) := Finset.sum_comm
    _ = ∑ i : Fin (k + 1), ∑ p : Rig.Slots N S.l, ∑ j, S.x j * ((if p.1 = j then √(S.wt j * step s (trees (S.l j)) i) * vec fr (S.l p.1) u p.2 else 0) * m i (.inr p)) := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by rw [if_neg hj.symm, zero_mul, mul_zero]) (by simp), if_pos rfl, knob]
      ring

variable {m : ℕ} (hm' : m ≤ M) (c : Bush (gauss (Bench m (Fin N) r (Rig.Slots N S.l))) k s)

/-- **The system with only the marks it needs.** -/
def bandOf : Band r s m (Fin N) (Rig.Slots N S.l) Y (St N r) := rowband S.h S.h0 S.hm S.wt_nonneg S.x m c S.ρ S.ν

/-- The energies agree. -/
theorem bandOf_H (hθ : S.θ = Real.pi / 2) (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (u : St N r) :
    (S.sys (front hm')).H S.x z u = (S.bandOf c).H Finset.univ ((fun i => z.1.1 (Fin.castLE hm' i), fun q => z.1.2 (S.used hm' q)), fun i q => z.2 i (S.used hm' q)) u := by
  set m₀ : Coef S.Marks k := Fin.cons z.1.2 z.2 with hm₀
  have a : (S.sys (front hm')).H S.x z u = S.P.net X S.θ S.h (front hm') z.1.1 (fun i w => m₀ i (.inl w)) (fr u) + ∑ j, S.x j * pair ((S.sys (front hm')).t j u) m₀ := rfl
  have b : (S.bandOf c).H Finset.univ ((fun i => z.1.1 (Fin.castLE hm' i), fun q => z.1.2 (S.used hm' q)), fun i q => z.2 i (S.used hm' q)) u =
      (S.bandOf c).en Finset.univ (fun i => z.1.1 (Fin.castLE hm' i)) (fun l q => m₀ l (S.used hm' q)) u := by
    rw [hm₀, cons_pull]; rfl
  rw [a, b, S.knob_pair, Rig.net, hθ, Rig.fld_pair, Real.cos_pi_div_two, zero_mul, add_zero, add_comm]
  change _ = pair (knob s S.l S.wt S.x u) (fun l p => m₀ l (.inr p)) + ∑ i, S.h.f (z.1.1 (Fin.castLE hm' i)) fun α => pair (stripe i α (fr u)) fun l q => m₀ l (S.used hm' q)
  congr 1
  rw [front, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext α
  rw [Rig.row_pair, stripe_pair, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, add_zero, one_mul]
  rfl

theorem used_law : MeasurePreserving (fun x : S.Marks → ℝ => fun q => x (S.used hm' q)) (gauss S.Marks) (gauss (Bench m (Fin N) r (Rig.Slots N S.l))) := draw_sub (μ := gaussianReal 0 1) (S.used_inj hm')

theorem rows_law (ν : Measure Y) [IsProbabilityMeasure ν] : MeasurePreserving (fun y : Fin M → Y => fun i => y (Fin.castLE hm' i)) (Measure.pi fun _ => ν) (Measure.pi fun _ : Fin m => ν) := draw_sub (μ := ν) (Fin.castLE_injective hm')

theorem band_int {M : ℕ} {a Z U : Type} [Fintype a] [Fintype Z] [MeasurableSpace U] (B : Band r s M a Z Y U) (E : Finset (Fin M)) :
    Integrable (fun p : (Fin M → Y) × (Bench M a r Z → ℝ) => (B.e + E.card * B.h.b) + B.K * mass1 p.2) ((Measure.pi fun _ : Fin M => B.ν).prod (gauss (Bench M a r Z))) :=
  (integrable_const _).add ((mass1_int.comp_snd _).const_mul _)

/-- **The mean log normalizers agree.** -/
theorem level_band (hθ : S.θ = Real.pi / 2) : S.level (front hm') - S.c.lift = (S.bandOf c).level Finset.univ - c.lift :=
  Bush.swap_level (S.used_law hm') ((rows_law hm' S.ν).prod (S.used_law hm')) (MeasurePreserving.id S.ρ) ((S.bandOf c).load Finset.univ) (S.bandOf_H hm' c hθ) S.c c
    (mass1_light (ι := S.Marks) ((S.sys (front hm')).K0 S.x)) (mass1_light (S.bandOf c).K0) S.h0 ((S.sys (front hm')).load S.x) ((S.sys (front hm')).a_int S.ν _) (band_int _ _)

/-- **The distances from a path agree.** -/
theorem dev_band (hθ : S.θ = Real.pi / 2) (h1 : ∀ i, s i < 1) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) : S.dev (front hm') C = (S.bandOf c).dev Finset.univ C := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  let Ψ : ℕ → St N r × St N r → ℝ := fun d v => ∑ α, ∑ β, |trail C d α β - ((fr v.1)ᵀ * fr v.2) α β|
  have mΨ (d : ℕ) : Measurable (Ψ d) := Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => by
    have : Measurable fun v : St N r × St N r => ((fr v.1)ᵀ * fr v.2) α β := by
      simp only [mul_apply, transpose_apply]
      exact Finset.measurable_fun_sum _ fun a _ => ((fr_meas a α).comp measurable_fst).mul ((fr_meas a β).comp measurable_snd)
    exact (measurable_const.sub this).abs
  have hΨ (d : ℕ) (v : St N r × St N r) : |Ψ d v| ≤ Fintype.card r * (Fintype.card r * 2) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact size1_le (A := of fun α β => trail C d α β - ((fr v.1)ᵀ * fr v.2) α β) fun α β => (abs_sub _ _).trans ((add_le_add (Scene.trail_entry hC _ α β) (cross_entry (fr_unit _) (fr_unit _) α β)).trans (by norm_num))
  have e := Bush.swap_two (S.used_law hm') ((rows_law hm' S.ν).prod (S.used_law hm')) (MeasurePreserving.id S.ρ) ((S.bandOf c).load Finset.univ) (S.bandOf_H hm' c hθ) S.c c
    (mass1_light (ι := S.Marks) ((S.sys (front hm')).K0 S.x)) (mass1_light (S.bandOf c).K0) S.h0 h1 S.hm ((S.sys (front hm')).load S.x) mΨ hΨ
  refine Eq.trans ?_ e
  have o (z z' : S.c.J × St N r) : S.off C z z' = Ψ (S.c.dist z.1 z'.1) (z.2, z'.2) := by
    simp only [off, hθ, Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, Ψ]
  rw [dev]
  simp only [o]
  rfl
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.level_band
#print axioms Projection.Gibbs.Scene.dev_band
