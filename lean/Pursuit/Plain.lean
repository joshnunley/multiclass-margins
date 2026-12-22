import Pursuit.Scene
/-! **Integration by parts in a system with rows.** The energy is a sum over the rows of a smooth
function of inputs that are linear in the marks, and one more term that is linear in the marks. The
direction of a mark can depend on several replicas. When it is orthogonal to the inputs of the first
replica, only the energies are differentiated. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

/-- One more draw, for a function of all draws. -/
theorem add_draw {S : Type} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} {K : (Fin n → S) × S → ℝ} (m : Measurable K) {B : ℝ} (hB : ∀ z, |K z| ≤ B) :
    ∫ s : Fin (n + 1) → S, K (fun j => s j.castSucc, s (Fin.last n)) ∂(Measure.pi fun _ => μ) = ∫ s : Fin n → S, ∫ b, K (s, b) ∂μ ∂(Measure.pi fun _ => μ) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n))
  have m' : Measurable fun z : S × (Fin n → S) => K (z.2, z.1) := m.comp (measurable_snd.prodMk measurable_fst)
  have ii : Integrable (fun z : S × (Fin n → S) => K (z.2, z.1)) (μ.prod (Measure.pi fun _ => μ)) :=
    Integrable.of_bound m'.aestronglyMeasurable B (Eventually.of_forall fun z => hB _)
  have a : ∫ s : Fin (n + 1) → S, K (fun j => s j.castSucc, s (Fin.last n)) ∂(Measure.pi fun _ => μ) = ∫ z, K (z.2, z.1) ∂μ.prod (Measure.pi fun _ => μ) := by
    rw [← e.map_eq, integral_map e.measurable.aemeasurable m'.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [a, integral_prod_symm _ ii]

/-- A system whose energy is a sum over rows and a term that is linear in the marks. -/
structure Plain (ι : Type) [Fintype ι] (k M : ℕ) (Y U κ : Type) [MeasurableSpace Y] [MeasurableSpace U] [Fintype κ] where
  h : Pot Y κ
  E : Finset (Fin M)
  R : Fin M → κ → U → Coef ι k
  R_meas : ∀ i α, Measurable (R i α)
  Λ : U → Coef ι k
  Λ_meas : Measurable Λ
  D : ℝ
  D0 : 0 ≤ D
  R_le : ∀ i α u l x, |R i α u l x| ≤ D
  Λ_le : ∀ u l x, |Λ u l x| ≤ D

namespace Plain
variable {ι : Type} [Fintype ι] {k M : ℕ} {Y U κ : Type} [MeasurableSpace Y] [MeasurableSpace U] [Fintype κ] (P : Plain ι k M Y U κ)

/-- The inputs of a row. -/
def inp (m : Coef ι k) (u : U) (i : Fin M) : κ → ℝ := fun α => pair (P.R i α u) m

/-- The energy as a function of the marks. -/
def en (y : Fin M → Y) (m : Coef ι k) (u : U) : ℝ := ∑ i ∈ P.E, P.h.f (y i) (P.inp m u i) + pair (P.Λ u) m

/-- The energy. -/
def H (z : ((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ := P.en z.1.1 (Fin.cons z.1.2 z.2) u

/-- The derivative of the energy in a direction that is shared up to a level. -/
def slope (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) (t : Coef ι k) : ℝ :=
  ∑ i ∈ P.E, ∑ α, P.h.f1 α (y i) (P.inp m u i) * meet d t (P.R i α u) + meet d t (P.Λ u)

theorem en_meas : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => P.en q.1.1 q.1.2 q.2 := by
  have m1 : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ => ?_) ?_
  · have a : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => P.inp q.1.2 q.2 i := measurable_pi_lambda _ fun α => by
      have := (pair_form (P.R_meas i α)).comp m1
      exact this
    have b : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => (q.1.1 i, P.inp q.1.2 q.2 i) := ((measurable_pi_apply i).comp measurable_fst.fst).prodMk a
    exact P.h.f_meas.comp b
  · have := (pair_form P.Λ_meas).comp m1
    exact this

theorem en_le (y : Fin M → Y) (m : Coef ι k) (u : U) : |P.en y m u| ≤ P.E.card * P.h.b + P.D * ∑ l, mass1 (m l) := by
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => P.h.f_le _ _).trans (le_of_eq ?_))) (pair_bound (P.Λ_le u) m))
  rw [Finset.sum_const, nsmul_eq_mul]

theorem load : Load (fun x => P.D * mass1 x) (fun p : (Fin M → Y) × (ι → ℝ) => P.E.card * P.h.b + P.D * mass1 p.2) P.H where
  meas := P.en_meas.comp ((measurable_fst.fst.fst.prodMk Rung.cons_state).prodMk measurable_snd)
  grow p z u := by
    refine (P.en_le _ _ _).trans (le_of_eq ?_)
    rw [Rung.cons_mass, ← Finset.mul_sum]; ring

variable {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {Q : Type} [MeasurableSpace Q] {τ : Q → c.J × Coef ι k} (hτ : Measurable τ) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ q l x, |(τ q).2 l x| ≤ B)

/-- A bound for the covariances. -/
def big (B : ℝ) : ℝ := (k + 1) * (Fintype.card ι * (B * P.D))

theorem big_nonneg {B : ℝ} (B0 : 0 ≤ B) : 0 ≤ P.big B := mul_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg B0 P.D0))

theorem meet_big {B : ℝ} (B0 : 0 ≤ B) {t v : Coef ι k} (ht : ∀ l x, |t l x| ≤ B) (hv : ∀ l x, |v l x| ≤ P.D) (d : ℕ) : |meet d t v| ≤ P.big B := by
  have e (l : Fin (k + 1)) : |if (l:ℕ) ≤ d then ∑ i, t l i * v l i else 0| ≤ Fintype.card ι * (B * P.D) := by
    split_ifs
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
      rw [abs_mul]
      exact mul_le_mul (ht l i) (hv l i) (abs_nonneg _) B0
    · rw [abs_zero]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg B0 P.D0)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => e l).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, big]; push_cast; ring

/-- The change of the inputs of a row. -/
def tilt (d : ℕ) (t : Coef ι k) (u : U) (i : Fin M) : κ → ℝ := fun α => meet d t (P.R i α u)

/-- The change of the energy. -/
def jump (ε : ℝ) (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) (t : Coef ι k) : ℝ :=
  ∑ i ∈ P.E, (P.h.f (y i) (fun α => P.inp m u i α + ε * P.tilt d t u i α) - P.h.f (y i) (P.inp m u i)) + ε * meet d t (P.Λ u)

theorem pair_shift (v m t : Coef ι k) (d : ℕ) (ε : ℝ) : pair v (fun l i => m l i + if (l:ℕ) ≤ d then ε * t l i else 0) = pair v m + ε * meet d t v := by
  rw [pair, pair, meet, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp

theorem en_shift (ε : ℝ) (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) (t : Coef ι k) :
    P.en y (fun l i => m l i + if (l:ℕ) ≤ d then ε * t l i else 0) u = P.en y m u + P.jump ε y m u d t := by
  have e (i : Fin M) : P.inp (fun l i => m l i + if (l:ℕ) ≤ d then ε * t l i else 0) u i = fun α => P.inp m u i α + ε * P.tilt d t u i α := funext fun α => pair_shift _ _ _ _ _
  rw [en, en, jump, pair_shift, Finset.sum_sub_distrib]
  simp only [e]
  ring

theorem jump_lip {B : ℝ} (B0 : 0 ≤ B) (ε ε' : ℝ) (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) {t : Coef ι k} (ht : ∀ l x, |t l x| ≤ B) :
    |P.jump ε y m u d t - P.jump ε' y m u d t| ≤ (P.E.card * (Fintype.card κ * P.h.L * P.big B) + P.big B) * |ε - ε'| := by
  have b0 := P.big_nonneg B0
  have e (i : Fin M) : |P.h.f (y i) (fun α => P.inp m u i α + ε * P.tilt d t u i α) - P.h.f (y i) (fun α => P.inp m u i α + ε' * P.tilt d t u i α)| ≤ Fintype.card κ * P.h.L * (P.big B * |ε - ε'|) := by
    refine P.h.lip (y i) (fun α => ?_) (mul_nonneg b0 (abs_nonneg _))
    rw [add_sub_add_left_eq_sub, ← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (P.meet_big B0 ht (P.R_le i α u) d) (abs_nonneg _)
  have f : P.jump ε y m u d t - P.jump ε' y m u d t = ∑ i ∈ P.E, (P.h.f (y i) (fun α => P.inp m u i α + ε * P.tilt d t u i α) - P.h.f (y i) (fun α => P.inp m u i α + ε' * P.tilt d t u i α)) + (ε - ε') * meet d t (P.Λ u) := by
    simp only [jump, Finset.sum_sub_distrib]; ring
  rw [f]
  have g : |(ε - ε') * meet d t (P.Λ u)| ≤ P.big B * |ε - ε'| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (P.meet_big B0 ht (P.Λ_le u) d) (abs_nonneg _)
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => e i)) g).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem jump_der (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) (t : Coef ι k) : HasDerivAt (fun ε => P.jump ε y m u d t) (P.slope y m u d t) 0 := by
  have l : HasDerivAt (fun ε : ℝ => ε * meet d t (P.Λ u)) (meet d t (P.Λ u)) 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const (meet d t (P.Λ u))
  refine HasDerivAt.add (HasDerivAt.fun_sum fun i _ => HasDerivAt.sub_const _ ?_) l
  have a : HasDerivAt (fun ε : ℝ => fun α => P.inp m u i α + ε * P.tilt d t u i α) (P.tilt d t u i) 0 := hasDerivAt_pi.mpr fun α => by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (P.tilt d t u i α)).const_add (P.inp m u i α)
  have b := P.h.der1 (y i) (fun α => P.inp m u i α + 0 * P.tilt d t u i α)
  have e := HasFDerivAt.comp_hasDerivAt (0:ℝ) b a
  refine e.congr_deriv ?_
  simp only [zero_mul, add_zero, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rfl

/-- Measurability of a covariance with a direction of the tree. -/
theorem meet_dir (hτ : Measurable τ) {v : U → Coef ι k} (hv : Measurable v) : Measurable fun q : Q × (c.J × U) => meet (c.dist (τ q.1).1 q.2.1) (τ q.1).2 (v q.2.2) := by
  have a : Measurable fun q : Q × (c.J × U) => (τ q.1, (q.2.1, v q.2.2)) := (hτ.comp measurable_fst).prodMk (measurable_snd.fst.prodMk (hv.comp measurable_snd.snd))
  have b := (meet_meas c).comp a
  exact b

/-- The marks at a leaf, measurable in everything. -/
theorem marks_at : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × c.J => marks c q.1 q.2 :=
  measurable_from_prod_countable_left fun j => cons_meas.comp (measurable_fst.snd.prodMk ((c.brm j).comp measurable_snd))

theorem inp_at (i : Fin M) : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × (c.J × U) => P.inp (marks c q.1 q.2.1) q.2.2 i := measurable_pi_lambda _ fun α => by
  have a : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × (c.J × U) => (marks c q.1 q.2.1, q.2.2) := ((marks_at c).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have b := (pair_form (P.R_meas i α)).comp a
  exact b

theorem tilt_at (i : Fin M) (α : κ) (hτ : Measurable τ) : Measurable fun q : Q × (c.J × U) => P.tilt (c.dist (τ q.1).1 q.2.1) (τ q.1).2 q.2.2 i α := meet_dir c hτ (P.R_meas i α)

theorem jump_at (hτ : Measurable τ) (ε : ℝ) : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) =>
    P.jump ε q.1.1.1.1 (marks c q.1.1 q.2.1) q.2.2 (c.dist (τ q.1.2).1 q.2.1) (τ q.1.2).2 := by
  have p1 : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
  have p2 : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
  have yi (i : Fin M) : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => q.1.1.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst.fst.fst
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ => Measurable.sub ?_ ?_) (((meet_dir c hτ P.Λ_meas).comp p2).const_mul ε)
  · have a : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => fun α => P.inp (marks c q.1.1 q.2.1) q.2.2 i α + ε * P.tilt (c.dist (τ q.1.2).1 q.2.1) (τ q.1.2).2 q.2.2 i α :=
      measurable_pi_lambda _ fun α => (((measurable_pi_apply α).comp (P.inp_at c i)).comp p1).add (((P.tilt_at c i α hτ).comp p2).const_mul ε)
    exact P.h.f_meas.comp ((yi i).prodMk a)
  · have a := (P.inp_at c i).comp p1
    exact P.h.f_meas.comp ((yi i).prodMk a)

theorem slope_at (hτ : Measurable τ) : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) =>
    P.slope q.1.1.1.1 (marks c q.1.1 q.2.1) q.2.2 (c.dist (τ q.1.2).1 q.2.1) (τ q.1.2).2 := by
  have p1 : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
  have p2 : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => (q.1.2, q.2) := measurable_fst.snd.prodMk measurable_snd
  have yi (i : Fin M) : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × Q) × (c.J × U) => q.1.1.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst.fst.fst
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Measurable.mul ?_ ?_) ((meet_dir c hτ P.Λ_meas).comp p2)
  · have a := (P.inp_at c i).comp p1
    exact (P.h.f1_meas α).comp ((yi i).prodMk a)
  · exact (P.tilt_at c i α hτ).comp p2

variable {σ : Measure (Fin M → Y)} [IsProbabilityMeasure σ] {ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)} (hW : Whole σ c ψ)
  (ρ : Measure U) [IsProbabilityMeasure ρ]

include hW in
/-- The marks after a move. -/
theorem marks_move (ε : ℝ) (q : c.J × Coef ι k) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (j : c.J) :
    marks c (ψ.move ε q ω) j = fun l i => marks c ω j l i + if (l:ℕ) ≤ c.dist q.1 j then ε * q.2 l i else 0 :=
  funext fun l => funext fun i => hW.move ε q.1 q.2 ω j l i

/-- **The energy with all its derivatives.** -/
def energy : Energy (ψ.pull hτ) (c.base ρ) where
  E ω z := c.energy P.H ω z
  meas := c.energy_meas P.load
  D ε ω q z := P.jump ε ω.1.1 (marks c ω z.1) z.2 (c.dist (τ q).1 z.1) (τ q).2
  D_meas ε := P.jump_at c hτ ε
  D' ω q z := P.slope ω.1.1 (marks c ω z.1) z.2 (c.dist (τ q).1 z.1) (τ q).2
  D'_meas := P.slope_at c hτ
  rate := P.E.card * (Fintype.card κ * P.h.L * P.big B) + P.big B
  step ε q ω z := by
    change Real.log (c.w z.1 (c.forget (ψ.move ε (τ q) ω).2)) + P.en (ψ.move ε (τ q) ω).1.1 (marks c (ψ.move ε (τ q) ω) z.1) z.2 = Real.log (c.w z.1 (c.forget ω.2)) + P.en ω.1.1 (marks c ω z.1) z.2 + _
    rw [hW.fix, hW.fst, marks_move c hW, P.en_shift, ← add_assoc]
  lip ω q z ε ε' _ _ := P.jump_lip B0 ε ε' _ _ _ _ (hB q)
  der ω q z := P.jump_der _ _ _ _ _
  fin := by
    obtain ⟨y, -, hy⟩ := c.sway (ρ := ρ) (mass1_light P.D0) P.load (σ.prod (gauss ι))
    change ∀ᵐ ω ∂ψ.P, _
    rw [hW.law]
    exact hy.mono fun ω h => h.int

theorem energy_gibbs (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) : (P.energy c hτ B0 hB hW ρ).gibbs ω = (c.base ρ).tilted (c.energy P.H ω) := rfl

theorem energy_av (n : ℕ) (Φ : (((Fin M → Y) × (ι → ℝ)) × c.A) → (Fin n → c.J × U) → ℝ) :
    (P.energy c hτ B0 hB hW ρ).av n Φ = draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy P.H ω)) n Φ := by
  change ∫ ω, _ ∂ψ.P = _
  rw [hW.law]; rfl
end Plain
end Projection.Gibbs
#print axioms Projection.Gibbs.Plain.energy
#print axioms Projection.Gibbs.add_draw
