import Pursuit.Coin
import Pursuit.Mute
/-! **One row next to its version on the tree.** The energy has a part that does not see the marks
in a set `A`, and one smooth function of several inputs. The inputs are linear in the marks. In the
first version they depend on the state and use only marks outside `A`. In the second they use only
marks in `A` and do not depend on the state. The rotation between the two is a `Blend`. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

section forms
variable {ι : Type} [Fintype ι] {k : ℕ}

theorem meet_le (d : ℕ) (t u : Coef ι k) {v : ℝ} (ht : meet k t t ≤ v) (hu : meet k u u ≤ v) : |meet d t u| ≤ v := by
  have h (m : Fin (k + 1)) (i : ι) : |t m i * u m i| ≤ (t m i * t m i + u m i * u m i) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|t m i| - |u m i|), abs_mul_abs_self (t m i), abs_mul_abs_self (u m i)]
  rw [meet_top] at ht hu
  have a : |meet d t u| ≤ ∑ m, ∑ i, (t m i * t m i + u m i * u m i) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    split_ifs
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h m i)
    · rw [abs_zero]
      exact Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (h m i)
  refine a.trans ?_
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  change pair t t / 2 + pair u u / 2 ≤ v
  linarith

theorem pair_bound {t : Coef ι k} {D : ℝ} (h : ∀ l i, |t l i| ≤ D) (m : Coef ι k) : |pair t m| ≤ D * ∑ l, mass1 (m l) := by
  unfold pair mass1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (abs_nonneg _)

theorem pair_form {U : Type} [MeasurableSpace U] {t : U → Coef ι k} (h : Measurable t) : Measurable fun q : Coef ι k × U => pair (t q.2) q.1 := by
  unfold pair
  refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have a : Measurable fun q : Coef ι k × U => t q.2 l i := (measurable_pi_apply i).comp ((measurable_pi_apply l).comp (h.comp measurable_snd))
  exact a.mul ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp measurable_fst))
end forms

/-- One row next to its version on the tree. -/
structure Rung (ι : Type) [Fintype ι] (k : ℕ) (Y₁ Y₂ : Type) [MeasurableSpace Y₁] [MeasurableSpace Y₂] (U : Type) [MeasurableSpace U]
    (κ : Type) [Fintype κ] (A : ι → Prop) [DecidablePred A] where
  H : Y₁ → Coef ι k → U → ℝ
  H_meas : Measurable fun q : (Y₁ × Coef ι k) × U => H q.1.1 q.1.2 q.2
  e : ℝ
  C : ℝ
  C0 : 0 ≤ C
  grow : ∀ y m u, |H y m u| ≤ e + C * ∑ l, mass1 (m l)
  blind : ∀ y m u, H y (fun l => mute A 0 (m l)) u = H y m u
  a : κ → Coef ι k
  t : κ → U → Coef ι k
  t_meas : ∀ α, Measurable (t α)
  D : ℝ
  D0 : 0 ≤ D
  a_le : ∀ α l i, |a α l i| ≤ D
  t_le : ∀ α u l i, |t α u l i| ≤ D
  a_in : ∀ α l i, ¬A i → a α l i = 0
  t_out : ∀ α u l i, A i → t α u l i = 0
  diag : ∀ u α β, meet k (t α u) (t β u) = meet k (a α) (a β)
  v : ℝ
  v_le : ∀ α, meet k (a α) (a α) ≤ v
  calm : ∀ α u d ε y m u', H y (fun l i => m l i + if (l:ℕ) ≤ d then ε * t α u l i else 0) u' = H y m u'
  f : Y₂ → (κ → ℝ) → ℝ
  f1 : κ → Y₂ → (κ → ℝ) → ℝ
  f2 : κ → κ → Y₂ → (κ → ℝ) → ℝ
  f_meas : Measurable (Function.uncurry f)
  f1_meas : ∀ α, Measurable (Function.uncurry (f1 α))
  f2_meas : ∀ α β, Measurable (Function.uncurry (f2 α β))
  der1 : ∀ y x, HasFDerivAt (f y) (∑ α, f1 α y x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α y x, HasFDerivAt (f1 α y) (∑ β, f2 α β y x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  b : ℝ
  f_le : ∀ y x, |f y x| ≤ b
  L : ℝ
  L0 : 0 ≤ L
  f1_le : ∀ α y x, |f1 α y x| ≤ L
  f2_le : ∀ α β y x, |f2 α β y x| ≤ L

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}

/-- The two directions of an input. -/
def dir (u : U) (q : κ × Bool) : Coef ι k := if q.2 then R.a q.1 else R.t q.1 u

theorem orth (d : ℕ) (α β : κ) (u : U) : meet d (R.a α) (R.t β u) = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : A i
    · rw [R.t_out β u m i h, mul_zero]
    · rw [R.a_in α m i h, zero_mul]
  · rfl

theorem orth' (d : ℕ) (α β : κ) (u : U) : meet d (R.t β u) (R.a α) = 0 := by
  rw [← R.orth d α β u]
  exact Finset.sum_congr rfl fun m _ => by simp only [mul_comm]

theorem dir_diag (u : U) (q : κ × Bool) : meet k (R.dir u q) (R.dir u q) ≤ R.v := by
  rcases q with ⟨α, _ | _⟩
  · exact (R.diag u α α).le.trans (R.v_le α)
  · exact R.v_le α

theorem calm_a (α : κ) (d : ℕ) (ε : ℝ) (y : Y₁) (m : Coef ι k) (u : U) : R.H y (fun l i => m l i + if (l:ℕ) ≤ d then ε * R.a α l i else 0) u = R.H y m u := by
  rw [← R.blind y m u, ← R.blind y (fun l i => m l i + if (l:ℕ) ≤ d then ε * R.a α l i else 0) u]
  congr 1
  funext l i
  by_cases h : A i
  · simp only [mute, h, if_true]
  · simp only [mute, h, if_false, R.a_in α l i h, mul_zero, ite_self, add_zero]

theorem calm_dir (u : U) (q : κ × Bool) (d : ℕ) (ε : ℝ) (y : Y₁) (m : Coef ι k) (u' : U) : R.H y (fun l i => m l i + if (l:ℕ) ≤ d then ε * R.dir u q l i else 0) u' = R.H y m u' := by
  rcases q with ⟨α, _ | _⟩
  · exact R.calm α u d ε y m u'
  · exact R.calm_a α d ε y m u'

variable {s : Fin k → ℝ} (c : Bush (gauss ι) k s)

/-- The label of a leaf, a state and an input. -/
def tag (z : (c.J × U) × (κ × Bool)) : c.J × Coef ι k := (z.1.1, R.dir z.1.2 z.2)

theorem dir_meas (q : κ × Bool) : Measurable fun u => R.dir u q := by
  rcases q with ⟨α, _ | _⟩
  · exact R.t_meas α
  · exact measurable_const

theorem tag_meas : Measurable (R.tag c) :=
  measurable_from_prod_countable_left fun q => measurable_fst.prodMk ((R.dir_meas q).comp measurable_snd)

/-- The part of the energy without the row. -/
def rest (p₁ : P₀ → Y₁) (z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ := R.H (p₁ z.1.1) (Fin.cons z.1.2 z.2) u

theorem cons_state : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => (Fin.cons q.1.1.2 q.1.2 : Coef ι k) :=
  cons_meas.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)

theorem rest_meas (m₁ : Measurable p₁) : Measurable (Function.uncurry (R.rest p₁)) := by
  have h : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((p₁ q.1.1.1, (Fin.cons q.1.1.2 q.1.2 : Coef ι k)), q.2) :=
    ((m₁.comp measurable_fst.fst.fst).prodMk cons_state).prodMk measurable_snd
  exact R.H_meas.comp h

theorem cons_mass (x : ι → ℝ) (z : Fin k → ι → ℝ) : ∑ l, mass1 ((Fin.cons x z : Coef ι k) l) = mass1 x + ∑ i, mass1 (z i) := by
  rw [Fin.sum_univ_succ]; simp

/-- An energy that is larger than all the others. -/
def big (p₁ : P₀ → Y₁) (n : ℝ) (z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ :=
  R.rest p₁ z u + (R.b + n * ∑ α, (|pair (R.a α) (Fin.cons z.1.2 z.2)| + |pair (R.t α u) (Fin.cons z.1.2 z.2)|))

/-- The rate of growth. -/
def rate (n : ℝ) : ℝ := R.C + n * (Fintype.card κ * (R.D + R.D))

theorem big_load (m₁ : Measurable p₁) {n : ℝ} (hn : 0 ≤ n) : Load (fun y => R.rate n * mass1 y) (fun p : P₀ × (ι → ℝ) => R.e + |R.b| + R.rate n * mass1 p.2) (R.big p₁ n) where
  meas := by
    refine (R.rest_meas m₁).add ((Measurable.const_mul (Finset.measurable_fun_sum _ fun α _ => ?_) n).const_add R.b)
    have a := (pair_form (U := U) (t := fun _ => R.a α) measurable_const).comp (cons_state.prodMk measurable_snd : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((Fin.cons q.1.1.2 q.1.2 : Coef ι k), q.2))
    have a' := (pair_form (R.t_meas α)).comp (cons_state.prodMk measurable_snd : Measurable fun q : ((P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((Fin.cons q.1.1.2 q.1.2 : Coef ι k), q.2))
    simp only [Function.comp_def] at a a'
    exact a.abs.add a'.abs
  grow p z u := by
    set m : Coef ι k := Fin.cons p.2 z with hm
    have e : ∑ l, mass1 (m l) = mass1 p.2 + ∑ i, mass1 (z i) := cons_mass _ _
    have q : |n * ∑ α, (|pair (R.a α) m| + |pair (R.t α u) m|)| ≤ n * (Fintype.card κ * ((R.D + R.D) * ∑ l, mass1 (m l))) := by
      rw [abs_mul, abs_of_nonneg hn, abs_of_nonneg (Finset.sum_nonneg fun α _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ => add_le_add (pair_bound (R.a_le α) m) (pair_bound (R.t_le α u) m)).trans (le_of_eq ?_)) hn
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul]
    refine (abs_add_le _ _).trans ((add_le_add (R.grow _ _ _) ((abs_add_le _ _).trans (add_le_add le_rfl q))).trans (le_of_eq ?_))
    change R.e + R.C * ∑ l, mass1 (m l) + _ = _
    rw [← Finset.mul_sum, e, rate]; ring

theorem rate_nonneg {n : ℝ} (hn : 0 ≤ n) : 0 ≤ R.rate n := add_nonneg R.C0 (mul_nonneg hn (mul_nonneg (Nat.cast_nonneg _) (add_nonneg R.D0 R.D0)))

theorem rest_load (m₁ : Measurable p₁) : Load (fun y => R.C * mass1 y) (fun p : P₀ × (ι → ℝ) => R.e + R.C * mass1 p.2) (R.rest p₁) where
  meas := R.rest_meas m₁
  grow p z u := by
    refine (R.grow _ _ _).trans (le_of_eq ?_)
    rw [cons_mass, ← Finset.mul_sum]; ring

variable {σ : Measure P₀} [IsProbabilityMeasure σ] {ψ : Field ((P₀ × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (hW : Whole σ c ψ)
  {ρ : Measure U} [IsProbabilityMeasure ρ]

include hW in
/-- Everything is integrable at almost every realization. -/
theorem env (m₁ : Measurable p₁) : ∀ᵐ ω ∂ψ.P, ∀ K : ℝ, Integrable (fun z : c.J × U => Real.exp (c.energy (R.rest p₁) ω z + R.b +
    K * ∑ α, (|pair (R.a α) (marks c ω z.1)| + |pair (R.t α z.2) (marks c ω z.1)|))) (c.base ρ) := by
  have h (n : ℕ) : ∀ᵐ ω ∂ψ.P, Integrable (fun z => Real.exp (c.energy (R.big p₁ n) ω z)) (c.base ρ) := by
    obtain ⟨y, -, hy⟩ := c.sway (ρ := ρ) (mass1_light (R.rate_nonneg (Nat.cast_nonneg n))) (R.big_load m₁ (Nat.cast_nonneg n)) (σ.prod (gauss ι))
    rw [hW.law]
    exact hy.mono fun ω h => h.int
  filter_upwards [ae_all_iff.mpr h] with ω hω K
  obtain ⟨n, hn⟩ := exists_nat_ge K
  have mj : Measurable fun z : c.J × U => (marks c ω z.1, z.2) := measurable_from_prod_countable_right fun j => by
    have : Measurable fun u : U => (marks c ω j, u) := measurable_const.prodMk measurable_id
    exact this
  have me : Measurable fun z : c.J × U => c.energy (R.rest p₁) ω z := (c.energy_meas (R.rest_load m₁)).comp measurable_prodMk_left
  have ms : Measurable fun z : c.J × U => ∑ α, (|pair (R.a α) (marks c ω z.1)| + |pair (R.t α z.2) (marks c ω z.1)|) := Finset.measurable_fun_sum _ fun α _ => by
    have a := (pair_form (U := U) (t := fun _ => R.a α) measurable_const).comp mj
    have a' := (pair_form (R.t_meas α)).comp mj
    simp only [Function.comp_def] at a a'
    exact a.abs.add a'.abs
  refine (hω n).mono' (((me.add_const _).add (ms.const_mul K)).exp).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have e : c.energy (R.big p₁ n) ω z = c.energy (R.rest p₁) ω z + (R.b + n * ∑ α, (|pair (R.a α) (marks c ω z.1)| + |pair (R.t α z.2) (marks c ω z.1)|)) := by
    simp only [Bush.energy, big, marks]; ring
  rw [e, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun α _ => add_nonneg (abs_nonneg _) (abs_nonneg _))))

theorem base_ne : NeZero (c.base ρ) := by
  obtain ⟨i⟩ : Nonempty c.J := inferInstance
  refine ⟨fun h => ?_⟩
  have e : (c.base ρ) ({i} ×ˢ univ) = 1 := by rw [Measure.prod_prod, Measure.count_singleton, measure_univ, one_mul]
  rw [h] at e
  simp at e

/-- **The rotation between the two versions of the row.** -/
def blend (ρ : Measure U) [IsProbabilityMeasure ρ] (m₁ : Measurable p₁) (m₂ : Measurable p₂) : Blend (ψ.pull (R.tag_meas c)) (c.base ρ) κ where
  H := c.energy (R.rest p₁)
  H_meas := c.energy_meas (R.rest_load m₁)
  H_calm ε z ω z' := by
    change Real.log (c.w z'.1 (c.forget (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).2)) + R.H (p₁ (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).1.1) (marks c (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω) z'.1) z'.2 =
      Real.log (c.w z'.1 (c.forget ω.2)) + R.H (p₁ ω.1.1) (marks c ω z'.1) z'.2
    rw [hW.fst, hW.fix, show marks c (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω) z'.1 = fun l i => marks c ω z'.1 l i + if (l:ℕ) ≤ c.dist z.1.1 z'.1 then ε * R.dir z.1.2 z.2 l i else 0 from
      funext fun l => funext fun i => hW.move _ _ _ _ _ _ _, R.calm_dir]
  a α z := (z, (α, true))
  b α z := (z, (α, false))
  a_meas _ := measurable_id.prodMk measurable_const
  b_meas _ := measurable_id.prodMk measurable_const
  cov q q' := meet (c.dist q.1.1 q'.1.1) (R.dir q.1.2 q.2) (R.dir q'.1.2 q'.2)
  cov_meas := (meet_meas c).comp (((R.tag_meas c).comp measurable_fst).prodMk ((R.tag_meas c).comp measurable_snd))
  v := R.v
  cov_le q q' := meet_le _ _ _ (R.dir_diag _ _) (R.dir_diag _ _)
  size_le q := by
    change ψ.size (q.1.1, R.dir q.1.2 q.2) ≤ R.v
    rw [hW.size]
    refine (le_of_eq ?_).trans (R.dir_diag q.1.2 q.2)
    rw [meet_top, pair]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => sq _
  add ε q ω q' := hW.add ε q.1.1 (R.dir q.1.2 q.2) ω q'.1.1 (R.dir q'.1.2 q'.2)
  ab α β z z' := R.orth _ α β z'.2
  ba α β z z' := R.orth' _ β α z.2
  f ω _ := R.f (p₂ ω.1.1)
  f1 α ω _ := R.f1 α (p₂ ω.1.1)
  f2 α β ω _ := R.f2 α β (p₂ ω.1.1)
  f_meas := R.f_meas.comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  f1_meas α := (R.f1_meas α).comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  f2_meas α β := (R.f2_meas α β).comp ((m₂.comp measurable_fst.fst.fst.fst).prodMk measurable_snd)
  f_calm ε z ω _ := by
    change R.f (p₂ (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).1.1) = _
    rw [hW.fst]
  f1_calm α ε z ω _ := by
    change R.f1 α (p₂ (ψ.move ε (z.1.1, R.dir z.1.2 z.2) ω).1.1) = _
    rw [hW.fst]
  der1 ω _ := R.der1 _
  der2 α ω _ := R.der2 α _
  L := R.L
  L0 := R.L0
  f1_le α ω _ := R.f1_le α _
  f2_le α β ω _ := R.f2_le α β _
  m _ := 0
  m_meas := measurable_const
  m_le _ := by rw [abs_zero]; exact R.L0
  env := by
    change ∀ᵐ ω ∂ψ.P, _
    filter_upwards [R.env c hW (ρ := ρ) m₁] with ω hω K
    refine (hω K).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have mf (q : κ × Bool) : Measurable fun z : c.J × U => ψ.g ω (z.1, R.dir z.2 q) := ψ.meas.comp (measurable_const.prodMk (measurable_fst.prodMk ((R.dir_meas q).comp measurable_snd)))
      exact ((((c.energy_meas (R.rest_load m₁)).comp measurable_prodMk_left).add measurable_const).add
        ((Finset.measurable_fun_sum _ fun α _ => (mf (α, true)).abs.add (mf (α, false)).abs).const_mul K)).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (add_le_add (add_le_add le_rfl (R.f_le _ _)) (le_of_eq ?_))
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      change |ψ.g ω (z.1, R.a α)| + |ψ.g ω (z.1, R.t α z.2)| = _
      rw [hW.g, hW.g]; rfl

variable (m₁ : Measurable p₁) (m₂ : Measurable p₂)

theorem blend_even (hd : ∀ j, c.dist j j = k) : (R.blend c hW ρ m₁ m₂).Even := ⟨fun z α β => by
  change meet (c.dist z.1 z.1) (R.a α) (R.a β) - meet (c.dist z.1 z.1) (R.t α z.2) (R.t β z.2) = 0
  rw [hd, R.diag, sub_self], fun _ => rfl⟩

/-- The energy with the first version of the row. -/
def live (p₁ : P₀ → Y₁) (p₂ : P₀ → Y₂) (z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ :=
  R.rest p₁ z u + R.f (p₂ z.1.1) fun α => pair (R.t α u) (Fin.cons z.1.2 z.2)

/-- The function of the row in the second version. -/
def bar (z : (Y₂ × (ι → ℝ)) × (Fin k → ι → ℝ)) : ℝ := R.f z.1.1 fun α => pair (R.a α) (Fin.cons z.1.2 z.2)

/-- The energy without the row, as a function of the reduced data. -/
def core (z : (Y₁ × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ := R.H z.1.1 (Fin.cons z.1.2 z.2) u

/-- The energy with the second version of the row. -/
def still (p₁ : P₀ → Y₁) (p₂ : P₀ → Y₂) : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ) → U → ℝ :=
  join (mute A 0) (mute (fun i => ¬A i) 0) (fun p => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) R.core R.bar

theorem cons_mute (B : ι → Prop) [DecidablePred B] (x : ι → ℝ) (z : Fin k → ι → ℝ) :
    (Fin.cons (mute B 0 x) fun l => mute B 0 (z l) : Coef ι k) = fun l => mute B 0 ((Fin.cons x z : Coef ι k) l) := by
  funext l
  refine Fin.cases ?_ (fun i => ?_) l <;> simp

theorem pair_a (α : κ) (m : Coef ι k) : pair (R.a α) (fun l => mute (fun i => ¬A i) 0 (m l)) = pair (R.a α) m := by
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A i
  · simp only [mute, h, not_true_eq_false, if_false]
  · rw [R.a_in α l i h, zero_mul, zero_mul]

theorem still_eq (z : (P₀ × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : R.still p₁ p₂ z u = R.rest p₁ z u + R.f (p₂ z.1.1) fun α => pair (R.a α) (Fin.cons z.1.2 z.2) := by
  rw [still, join, core, bar, rest]
  simp only [cons_mute, R.blind, R.pair_a]
  rw [add_comm]

theorem blend_X (θ : ℝ) (ω : (P₀ × (ι → ℝ)) × c.A) (z : c.J × U) (α : κ) :
    (R.blend c hW ρ m₁ m₂).X θ ω z α = Real.sin θ * pair (R.a α) (marks c ω z.1) + Real.cos θ * pair (R.t α z.2) (marks c ω z.1) := by
  change Real.sin θ * ψ.g ω (z.1, R.a α) + Real.cos θ * ψ.g ω (z.1, R.t α z.2) = _
  rw [hW.g, hW.g]; rfl

theorem blend_live (ω : (P₀ × (ι → ℝ)) × c.A) : (R.blend c hW ρ m₁ m₂).E 0 ω = c.energy (R.live p₁ p₂) ω := by
  funext z
  have x : (R.blend c hW ρ m₁ m₂).X 0 ω z = fun α => pair (R.t α z.2) (marks c ω z.1) := funext fun α => by rw [blend_X, Real.sin_zero, Real.cos_zero]; ring
  change c.energy (R.rest p₁) ω z + R.f (p₂ ω.1.1) ((R.blend c hW ρ m₁ m₂).X 0 ω z) + Real.sin 0 ^ 2 * 0 = _
  rw [x, Bush.energy, Bush.energy, live, mul_zero, add_zero, add_assoc]; rfl

theorem blend_still (ω : (P₀ × (ι → ℝ)) × c.A) : (R.blend c hW ρ m₁ m₂).E (Real.pi / 2) ω = c.energy (R.still p₁ p₂) ω := by
  funext z
  have x : (R.blend c hW ρ m₁ m₂).X (Real.pi / 2) ω z = fun α => pair (R.a α) (marks c ω z.1) := funext fun α => by rw [blend_X, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  change c.energy (R.rest p₁) ω z + R.f (p₂ ω.1.1) ((R.blend c hW ρ m₁ m₂).X (Real.pi / 2) ω z) + Real.sin (Real.pi / 2) ^ 2 * 0 = _
  rw [x, Bush.energy, Bush.energy, still_eq, mul_zero, add_zero, add_assoc]; rfl
end Rung
end Projection.Gibbs
#print axioms Projection.Gibbs.Rung.blend
#print axioms Projection.Gibbs.Rung.blend_even
#print axioms Projection.Gibbs.Rung.blend_live
#print axioms Projection.Gibbs.Rung.blend_still
