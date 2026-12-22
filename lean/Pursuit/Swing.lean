import Pursuit.Rung
import Pursuit.Swap
import Pursuit.RungFree
import Pursuit.StirMake
/-! **A general exchange of inputs on the tree.** The energy has a part that does not see the
directions of the inputs, a smooth function of finitely many inputs that are linear in the marks, and
a correction that depends on the state. Each input is a rotation of two orthogonal directions, and both
may depend on the state. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

/-- The data of an exchange. -/
structure Swing (ι : Type) [Fintype ι] (k : ℕ) (Y : Type) [MeasurableSpace Y] (U : Type) [MeasurableSpace U] (κ : Type) [Fintype κ] where
  H : Y → Coef ι k → U → ℝ
  H_meas : Measurable fun q : (Y × Coef ι k) × U => H q.1.1 q.1.2 q.2
  e : ℝ
  C : ℝ
  C0 : 0 ≤ C
  grow : ∀ y m u, |H y m u| ≤ e + C * ∑ l, mass1 (m l)
  /-- The two directions of an input. -/
  dir : κ × Bool → U → Coef ι k
  dir_meas : ∀ q, Measurable (dir q)
  orth : ∀ d α β u u', meet d (dir (α, true) u) (dir (β, false) u') = 0
  v : ℝ
  v_le : ∀ q u, meet k (dir q u) (dir q u) ≤ v
  calm : ∀ q u d ε y m u', H y (fun l i => m l i + if (l:ℕ) ≤ d then ε * dir q u l i else 0) u' = H y m u'
  f : Y → (κ → ℝ) → ℝ
  f1 : κ → Y → (κ → ℝ) → ℝ
  f2 : κ → κ → Y → (κ → ℝ) → ℝ
  f_meas : Measurable (Function.uncurry f)
  f1_meas : ∀ α, Measurable (Function.uncurry (f1 α))
  f2_meas : ∀ α β, Measurable (Function.uncurry (f2 α β))
  der1 : ∀ y x, HasFDerivAt (f y) (∑ α, f1 α y x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α y x, HasFDerivAt (f1 α y) (∑ β, f2 α β y x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  b : ℝ
  f_zero : ∀ y, |f y 0| ≤ b
  L : ℝ
  L0 : 0 ≤ L
  f1_le : ∀ α y x, |f1 α y x| ≤ L
  f2_le : ∀ α β y x, |f2 α β y x| ≤ L
  w : U → ℝ
  w_meas : Measurable w
  w_le : ∀ u, |w u| ≤ L

theorem meet_symm {ι : Type} [Fintype ι] {k : ℕ} (d : ℕ) (t u : Coef ι k) : meet d t u = meet d u t := by
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rfl

namespace Swing
variable {ι : Type} [Fintype ι] {k : ℕ} {Y : Type} [MeasurableSpace Y] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (R : Swing ι k Y U κ)

theorem v0 [Nonempty κ] [Nonempty U] : 0 ≤ R.v := by
  have h := R.v_le (Classical.arbitrary κ, true) (Classical.arbitrary U)
  refine le_trans ?_ h
  rw [meet_top, pair]
  exact Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem dir_le (q : κ × Bool) (u : U) (l : Fin (k + 1)) (i : ι) : |R.dir q u l i| ≤ √R.v := (coef_sq_le _ l i).trans (Real.sqrt_le_sqrt (R.v_le q u))

/-- The rest of the energy at the marks of a leaf. -/
def rest (z : (Y × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ := R.H z.1.1 (Fin.cons z.1.2 z.2) u

/-- The input at an angle. -/
def feed (θ : ℝ) (α : κ) (u : U) (m : Coef ι k) : ℝ := Real.sin θ * pair (R.dir (α, true) u) m + Real.cos θ * pair (R.dir (α, false) u) m

/-- **The energy at an angle.** -/
def full (θ : ℝ) (z : (Y × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ :=
  R.rest z u + (R.f z.1.1 (fun α => R.feed θ α u (Fin.cons z.1.2 z.2)) + Real.sin θ ^ 2 * R.w u)

theorem cons_state' : Measurable fun q : ((Y × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => (Fin.cons q.1.1.2 q.1.2 : Coef ι k) :=
  cons_meas.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)

theorem rest_meas : Measurable (Function.uncurry R.rest) :=
  R.H_meas.comp (((measurable_fst.fst.fst).prodMk cons_state').prodMk measurable_snd : Measurable fun q : ((Y × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((q.1.1.1, (Fin.cons q.1.1.2 q.1.2 : Coef ι k)), q.2))

theorem pair_state (q : κ × Bool) : Measurable fun p : ((Y × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => pair (R.dir q p.2) (Fin.cons p.1.1.2 p.1.2) := by
  have a := (pair_form (R.dir_meas q)).comp (cons_state'.prodMk measurable_snd : Measurable fun q : ((Y × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => ((Fin.cons q.1.1.2 q.1.2 : Coef ι k), q.2))
  exact a

/-- An energy that is larger than all the others. -/
def big (n : ℝ) (z : (Y × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ :=
  R.rest z u + (R.b + n * ∑ α, (|pair (R.dir (α, true) u) (Fin.cons z.1.2 z.2)| + |pair (R.dir (α, false) u) (Fin.cons z.1.2 z.2)|))

/-- The rate of growth. -/
def rate (n : ℝ) : ℝ := R.C + n * (Fintype.card κ * (√R.v + √R.v))

theorem rate_nonneg {n : ℝ} (hn : 0 ≤ n) : 0 ≤ R.rate n := add_nonneg R.C0 (mul_nonneg hn (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

theorem big_load {n : ℝ} (hn : 0 ≤ n) : Load (fun y => R.rate n * mass1 y) (fun p : Y × (ι → ℝ) => R.e + |R.b| + R.rate n * mass1 p.2) (R.big n) where
  meas := R.rest_meas.add ((Measurable.const_mul (Finset.measurable_fun_sum _ fun α _ => (R.pair_state (α, true)).abs.add (R.pair_state (α, false)).abs) n).const_add R.b)
  grow p z u := by
    set m : Coef ι k := Fin.cons p.2 z with hm
    have e : ∑ l, mass1 (m l) = mass1 p.2 + ∑ i, mass1 (z i) := Rung.cons_mass _ _
    have q : |n * ∑ α, (|pair (R.dir (α, true) u) m| + |pair (R.dir (α, false) u) m|)| ≤ n * (Fintype.card κ * ((√R.v + √R.v) * ∑ l, mass1 (m l))) := by
      rw [abs_mul, abs_of_nonneg hn, abs_of_nonneg (Finset.sum_nonneg fun α _ => add_nonneg (abs_nonneg _) (abs_nonneg _))]
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun α _ => add_le_add (pair_bound (R.dir_le (α, true) u) m) (pair_bound (R.dir_le (α, false) u) m)).trans (le_of_eq ?_)) hn
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul]
    refine (abs_add_le _ _).trans ((add_le_add (R.grow _ _ _) ((abs_add_le _ _).trans (add_le_add le_rfl q))).trans (le_of_eq ?_))
    change R.e + R.C * ∑ l, mass1 (m l) + _ = _
    rw [← Finset.mul_sum, e, rate]; ring

theorem rest_load : Load (fun y => R.C * mass1 y) (fun p : Y × (ι → ℝ) => R.e + R.C * mass1 p.2) R.rest where
  meas := R.rest_meas
  grow p z u := by
    refine (R.grow _ _ _).trans (le_of_eq ?_)
    rw [Rung.cons_mass, ← Finset.mul_sum]; ring

theorem f_lin (y : Y) (x : κ → ℝ) : |R.f y x| ≤ R.b + R.L * ∑ α, |x α| := by
  have h := partial_lip (R.der1 y) (fun α x => R.f1_le α y x) x 0
  simp only [Pi.zero_apply, sub_zero] at h
  have t := abs_sub_abs_le_abs_sub (R.f y x) (R.f y 0)
  linarith [R.f_zero y]

theorem full_load (θ : ℝ) : Load (fun y => R.rate R.L * mass1 y) (fun p : Y × (ι → ℝ) => R.e + |R.b| + R.L + R.rate R.L * mass1 p.2) (R.full θ) where
  meas := by
    refine R.rest_meas.add (Measurable.add ?_ ((R.w_meas.comp measurable_snd).const_mul _))
    have a : Measurable fun q : ((Y × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => fun α => R.feed θ α q.2 (Fin.cons q.1.1.2 q.1.2) :=
      measurable_pi_lambda _ fun α => ((R.pair_state (α, true)).const_mul _).add ((R.pair_state (α, false)).const_mul _)
    exact R.f_meas.comp (measurable_fst.fst.fst.prodMk a)
  grow p z u := by
    have h := (R.big_load R.L0).grow p z u
    set m : Coef ι k := Fin.cons p.2 z with hm
    have e : ∑ l, mass1 (m l) = mass1 p.2 + ∑ i, mass1 (z i) := Rung.cons_mass _ _
    have q : R.L * ∑ α, |R.feed θ α u m| ≤ R.L * (Fintype.card κ * ((√R.v + √R.v) * ∑ l, mass1 (m l))) := by
      refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (g := fun _ => (√R.v + √R.v) * ∑ l, mass1 (m l)) fun α _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))) R.L0
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, add_mul]
      exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (pair_bound (R.dir_le (α, true) u) m))
        ((mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (pair_bound (R.dir_le (α, false) u) m))
    have w : |Real.sin θ ^ 2 * R.w u| ≤ R.L := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_sq_le_one θ)).trans (R.w_le u)
    have f := R.f_lin p.1 fun α => R.feed θ α u m
    refine (abs_add_le _ _).trans ((add_le_add (R.grow _ _ _) ((abs_add_le _ _).trans (add_le_add (f.trans (add_le_add (le_abs_self _) q)) w))).trans (le_of_eq ?_))
    change R.e + R.C * ∑ l, mass1 (m l) + _ = _
    rw [← Finset.mul_sum, e, rate]; ring

variable {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure Y} [IsProbabilityMeasure σ] {ψ : Field ((Y × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (hW : Whole σ c ψ)
  {ρ : Measure U} [IsProbabilityMeasure ρ]

include hW in
/-- Everything is integrable at almost every realization. -/
theorem env : ∀ᵐ ω ∂ψ.P, ∀ K : ℝ, Integrable (fun z : c.J × U => Real.exp (c.energy R.rest ω z + R.b +
    K * ∑ α, (|pair (R.dir (α, true) z.2) (marks c ω z.1)| + |pair (R.dir (α, false) z.2) (marks c ω z.1)|))) (c.base ρ) := by
  have h (n : ℕ) : ∀ᵐ ω ∂ψ.P, Integrable (fun z => Real.exp (c.energy (R.big n) ω z)) (c.base ρ) := by
    obtain ⟨y, -, hy⟩ := c.sway (ρ := ρ) (mass1_light (R.rate_nonneg (Nat.cast_nonneg n))) (R.big_load (Nat.cast_nonneg n)) (σ.prod (gauss ι))
    rw [hW.law]
    exact hy.mono fun ω h => h.int
  filter_upwards [ae_all_iff.mpr h] with ω hω K
  obtain ⟨n, hn⟩ := exists_nat_ge K
  have mj : Measurable fun z : c.J × U => (marks c ω z.1, z.2) := measurable_from_prod_countable_right fun j => by
    have : Measurable fun u : U => (marks c ω j, u) := measurable_const.prodMk measurable_id
    exact this
  have me : Measurable fun z : c.J × U => c.energy R.rest ω z := (c.energy_meas R.rest_load).comp measurable_prodMk_left
  have ms : Measurable fun z : c.J × U => ∑ α, (|pair (R.dir (α, true) z.2) (marks c ω z.1)| + |pair (R.dir (α, false) z.2) (marks c ω z.1)|) := Finset.measurable_fun_sum _ fun α _ => by
    have a := (pair_form (R.dir_meas (α, true))).comp mj
    have a' := (pair_form (R.dir_meas (α, false))).comp mj
    simp only [Function.comp_def] at a a'
    exact a.abs.add a'.abs
  refine (hω n).mono' (((me.add_const _).add (ms.const_mul K)).exp).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  have e : c.energy (R.big n) ω z = c.energy R.rest ω z + (R.b + n * ∑ α, (|pair (R.dir (α, true) z.2) (marks c ω z.1)| + |pair (R.dir (α, false) z.2) (marks c ω z.1)|)) := by
    simp only [Bush.energy, big, marks]; ring
  rw [e, add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (Finset.sum_nonneg fun α _ => add_nonneg (abs_nonneg _) (abs_nonneg _))))

/-- The place of an input at a state. -/
def tag (z : (c.J × U) × (κ × Bool)) : c.J × Coef ι k := (z.1.1, R.dir z.2 z.1.2)

theorem tag_meas : Measurable (R.tag c) :=
  measurable_from_prod_countable_left fun q => measurable_fst.prodMk ((R.dir_meas q).comp measurable_snd)

/-- **The rotation between the two directions.** -/
def blend (ρ : Measure U) [IsProbabilityMeasure ρ] : Blend (ψ.pull (R.tag_meas c)) (c.base ρ) κ where
  H := c.energy R.rest
  H_meas := c.energy_meas R.rest_load
  H_calm ε z ω z' := by
    change Real.log (c.w z'.1 (c.forget (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω).2)) + R.H (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω).1.1 (marks c (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω) z'.1) z'.2 =
      Real.log (c.w z'.1 (c.forget ω.2)) + R.H ω.1.1 (marks c ω z'.1) z'.2
    rw [hW.fst, hW.fix, show marks c (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω) z'.1 = fun l i => marks c ω z'.1 l i + if (l:ℕ) ≤ c.dist z.1.1 z'.1 then ε * R.dir z.2 z.1.2 l i else 0 from
      funext fun l => funext fun i => hW.move _ _ _ _ _ _ _, R.calm]
  a α z := (z, (α, true))
  b α z := (z, (α, false))
  a_meas _ := measurable_id.prodMk measurable_const
  b_meas _ := measurable_id.prodMk measurable_const
  cov q q' := meet (c.dist q.1.1 q'.1.1) (R.dir q.2 q.1.2) (R.dir q'.2 q'.1.2)
  cov_meas := (meet_meas c).comp (((R.tag_meas c).comp measurable_fst).prodMk ((R.tag_meas c).comp measurable_snd))
  v := R.v
  cov_le q q' := meet_le _ _ _ (R.v_le _ _) (R.v_le _ _)
  size_le q := by
    change ψ.size (q.1.1, R.dir q.2 q.1.2) ≤ R.v
    rw [hW.size]
    refine (le_of_eq ?_).trans (R.v_le q.2 q.1.2)
    rw [meet_top, pair]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => sq _
  add ε q ω q' := hW.add ε q.1.1 (R.dir q.2 q.1.2) ω q'.1.1 (R.dir q'.2 q'.1.2)
  ab α β z z' := R.orth _ α β z.2 z'.2
  ba α β z z' := (meet_symm _ _ _).trans (R.orth _ β α z'.2 z.2)
  f ω _ := R.f ω.1.1
  f1 α ω _ := R.f1 α ω.1.1
  f2 α β ω _ := R.f2 α β ω.1.1
  f_meas := R.f_meas.comp (measurable_fst.fst.fst.fst.prodMk measurable_snd)
  f1_meas α := (R.f1_meas α).comp (measurable_fst.fst.fst.fst.prodMk measurable_snd)
  f2_meas α β := (R.f2_meas α β).comp (measurable_fst.fst.fst.fst.prodMk measurable_snd)
  f_calm ε z ω _ := by
    change R.f (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω).1.1 = _
    rw [hW.fst]
  f1_calm α ε z ω _ := by
    change R.f1 α (ψ.move ε (z.1.1, R.dir z.2 z.1.2) ω).1.1 = _
    rw [hW.fst]
  der1 ω _ := R.der1 _
  der2 α ω _ := R.der2 α _
  L := R.L
  L0 := R.L0
  f1_le α ω _ := R.f1_le α _
  f2_le α β ω _ := R.f2_le α β _
  m z := R.w z.2
  m_meas := R.w_meas.comp measurable_snd
  m_le z := R.w_le z.2
  env := by
    change ∀ᵐ ω ∂ψ.P, _
    filter_upwards [R.env c hW (ρ := ρ)] with ω hω K
    refine (hω K).mono' ?_ (Eventually.of_forall fun z => ?_)
    · have mf (q : κ × Bool) : Measurable fun z : c.J × U => ψ.g ω (z.1, R.dir q z.2) := ψ.meas.comp (measurable_const.prodMk (measurable_fst.prodMk ((R.dir_meas q).comp measurable_snd)))
      exact ((((c.energy_meas R.rest_load).comp measurable_prodMk_left).add measurable_const).add
        ((Finset.measurable_fun_sum _ fun α _ => (mf (α, true)).abs.add (mf (α, false)).abs).const_mul K)).exp.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr (add_le_add (add_le_add le_rfl (R.f_zero _)) (le_of_eq ?_))
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      change |ψ.g ω (z.1, R.dir (α, true) z.2)| + |ψ.g ω (z.1, R.dir (α, false) z.2)| = _
      rw [hW.g, hW.g]; rfl

theorem blend_X (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z : c.J × U) : (R.blend c hW ρ).X θ ω z = fun α => R.feed θ α z.2 (marks c ω z.1) := by
  funext α
  change Real.sin θ * ψ.g ω (z.1, R.dir (α, true) z.2) + Real.cos θ * ψ.g ω (z.1, R.dir (α, false) z.2) = _
  rw [hW.g, hW.g]; rfl

theorem blend_E (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) : (R.blend c hW ρ).E θ ω = c.energy (R.full θ) ω := by
  funext z
  change c.energy R.rest ω z + R.f ω.1.1 ((R.blend c hW ρ).X θ ω z) + Real.sin θ ^ 2 * R.w z.2 = _
  rw [R.blend_X c hW, Bush.energy, Bush.energy, full, add_assoc, add_assoc]; rfl

/-- The averages at an angle. -/
def mean (ρ : Measure U) (σ : Measure Y) (θ : ℝ) (n : ℕ) (Φ : (Y × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ) : ℝ :=
  draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.full θ) ω)) n Φ

theorem blend_av (θ : ℝ) (n : ℕ) (Φ : (Y × (ι → ℝ)) × c.A → (Fin n → c.J × U) → ℝ) : ((R.blend c hW ρ).at' θ).av n Φ = R.mean c ρ σ θ n Φ := by
  change ∫ ω, ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => (c.base ρ).tilted ((R.blend c hW ρ).E θ ω)) ∂ψ.P = _
  simp only [R.blend_E c hW, hW.law]; rfl

/-- The mean log normalizer at an angle. -/
def level (ρ : Measure U) (σ : Measure Y) (θ : ℝ) : ℝ := ∫ ω, c.press ρ (R.full θ) ω ∂(σ.prod (gauss ι)).prod c.μ

/-- The difference of the covariances of two inputs at two states. -/
def jump (d : ℕ) (u u' : U) (α β : κ) : ℝ := meet d (R.dir (α, true) u) (R.dir (β, true) u') - meet d (R.dir (α, false) u) (R.dir (β, false) u')

/-- The term of a pair of states. -/
def duet (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z z' : c.J × U) : ℝ :=
  ∑ α, ∑ β, R.f1 α ω.1.1 (fun α => R.feed θ α z.2 (marks c ω z.1)) * R.jump (c.dist z.1 z'.1) z.2 z'.2 α β * R.f1 β ω.1.1 (fun α => R.feed θ α z'.2 (marks c ω z'.1))

/-- The term of one state. -/
def solo (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z : c.J × U) : ℝ :=
  ∑ α, ∑ β, R.jump (c.dist z.1 z.1) z.2 z.2 α β * R.f2 α β ω.1.1 (fun α => R.feed θ α z.2 (marks c ω z.1)) + 2 * R.w z.2 + R.duet c θ ω z z

theorem blend_pair (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z z' : c.J × U) : (R.blend c hW ρ).pair θ ω z z' = R.duet c θ ω z z' := by
  rw [Blend.pair, R.blend_X c hW, R.blend_X c hW]; rfl

theorem blend_self (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z : c.J × U) : (R.blend c hW ρ).self θ ω z + (R.blend c hW ρ).pair θ ω z z = R.solo c θ ω z := by
  rw [R.blend_pair c hW, Blend.self, R.blend_X c hW]; rfl
end Swing
end Projection.Gibbs
#print axioms Projection.Gibbs.Swing.blend
#print axioms Projection.Gibbs.Swing.blend_E
