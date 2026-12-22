import Pursuit.HoistForm
import Pursuit.SceneFlow
/-! **Two frames, one with a new coordinate.** The rows see a rotation of two frames that depend on one
state. A tree with a linear field on the new coordinate is rotated with the second frame, and so are
the perturbations. The energies at the two ends are those of the larger system, and of the smaller
system with a Gaussian term. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk


section lines
variable {M k : ℕ} {a r Z : Type} [Fintype a] [Fintype r] [Fintype Z]

/-- The direction of an input of a row for a matrix. -/
def stripe (i : Fin M) (α : r) (G : Matrix a r ℝ) : Coef (Bench M a r Z) k := fun l => Sum.elim (fun p => if p.1 = i then (if (l:ℕ) = 0 then G p.2 α else 0) else 0) fun _ => 0

/-- A direction in the other marks. -/
def far (M : ℕ) (a r : Type) (t : Coef Z k) : Coef (Bench M a r Z) k := fun l => Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (t l))

theorem stripe_pair (i : Fin M) (α : r) (G : Matrix a r ℝ) (m : Coef (Bench M a r Z) k) : pair (stripe i α G) m = ∑ x, G x α * m 0 (.inl (i, x)) := by
  have e (l : Fin (k + 1)) : ∑ x, stripe (Z := Z) i α G l x * m l x = if (l:ℕ) = 0 then ∑ x, G x α * m l (.inl (i, x)) else 0 := by
    simp only [Fintype.sum_sum_type, stripe, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    split_ifs
    · rfl
    · simp
  simp only [pair, e]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    exact if_neg fun h => hl (Fin.ext (by simpa using h))
  · simp

theorem stripe_meet (d : ℕ) (i j : Fin M) (α β : r) (G H : Matrix a r ℝ) : meet d (stripe (Z := Z) (k := k) i α G) (stripe j β H) = if i = j then (Gᵀ * H) α β else 0 := by
  have e (l : Fin (k + 1)) : ∑ x, stripe (Z := Z) i α G l x * stripe j β H l x = if (l:ℕ) = 0 then (if i = j then (Gᵀ * H) α β else 0) else 0 := by
    simp only [Fintype.sum_sum_type, stripe, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    split_ifs
    · rw [mul_apply]; rfl
    all_goals simp
  simp only [meet, e]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    rw [if_neg (show ¬(l:ℕ) = 0 from fun h => hl (Fin.ext (by simpa using h))), ite_self]
  · simp

theorem stripe_far (d : ℕ) (i : Fin M) (α : r) (G : Matrix a r ℝ) (t : Coef Z k) : meet d (stripe i α G) (far M a r t) = 0 := by
  refine meet_zero d fun l x => ?_
  rcases x with x | x <;> simp [stripe, far]

theorem far_stripe (d : ℕ) (i : Fin M) (α : r) (G : Matrix a r ℝ) (t : Coef Z k) : meet d (far M a r t) (stripe i α G) = 0 := by rw [meet_symm, stripe_far]

theorem far_meet (d : ℕ) (t u : Coef Z k) : meet d (far M a r t) (far M a r u) = meet d t u := by
  simp only [meet, far, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, zero_add]

theorem far_pair (t : Coef Z k) (m : Coef (Bench M a r Z) k) : pair (far M a r t) m = pair t fun l z => m l (.inr (.inr z)) := by
  simp only [pair, far, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]

theorem stripe_meas {A : Type} [MeasurableSpace A] {G : A → Matrix a r ℝ} (h : ∀ x α, Measurable fun t => G t x α) (i : Fin M) (α : r) : Measurable fun t => (stripe i α (G t) : Coef (Bench M a r Z) k) := by
  refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun x => ?_
  rcases x with x | x
  · simp only [stripe, Sum.elim_inl]
    split_ifs
    · exact h _ _
    · exact measurable_const
    · exact measurable_const
  · exact measurable_const

theorem far_meas {A : Type} [MeasurableSpace A] {t : A → Coef Z k} (h : Measurable t) : Measurable fun q => far M a r (t q) := by
  refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun x => ?_
  rcases x with x | x | x
  · exact measurable_const
  · exact measurable_const
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply l).comp h)

/-- Two directions in separate sets of marks. -/
def coupled {Z' : Type} (t : Coef Z k) (u : Coef Z' k) : Coef (Z ⊕ Z') k := fun l => Sum.elim (t l) (u l)

theorem coupled_meet {Z' : Type} [Fintype Z'] (d : ℕ) (t t' : Coef Z k) (u u' : Coef Z' k) : meet d (coupled t u) (coupled t' u') = meet d t t' + meet d u u' := by
  simp only [meet, coupled, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

theorem coupled_pair {Z' : Type} [Fintype Z'] (t : Coef Z k) (u : Coef Z' k) (m : Coef (Z ⊕ Z') k) : pair (coupled t u) m = pair t (fun l z => m l (.inl z)) + pair u fun l z => m l (.inr z) := by
  simp only [pair, coupled, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_add_distrib]

theorem coupled_meas {Z' : Type} {A : Type} [MeasurableSpace A] {t : A → Coef Z k} {u : A → Coef Z' k} (h : Measurable t) (h' : Measurable u) : Measurable fun q => coupled (t q) (u q) := by
  refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun x => ?_
  rcases x with x | x
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply l).comp h)
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply l).comp h')

theorem meet_zero_left (d : ℕ) (t : Coef Z k) : meet d 0 t = 0 := meet_zero d fun l x => by simp
theorem meet_zero_right (d : ℕ) (t : Coef Z k) : meet d t 0 = 0 := meet_zero d fun l x => by simp
theorem pair_zero_left (m : Coef Z k) : pair 0 m = 0 := by simp [pair]

/-- The direction of a linear field with increments `A`. -/
def beamer (A : Fin (k + 1) → Mat r) (z : r → ℝ) : Coef r k := fun l β => ∑ α, z α * A l α β

theorem beamer_meet (A : Fin (k + 1) → Mat r) (d : ℕ) (z z' : r → ℝ) : meet d (beamer A z) (beamer A z') = bilin z (trail A d) z' := by
  have e (l : Fin (k + 1)) : ∑ γ, beamer A z l γ * beamer A z' l γ = ∑ α, ∑ β, z α * (∑ γ, A l α γ * A l β γ) * z' β :=
    calc ∑ γ, beamer A z l γ * beamer A z' l γ = ∑ γ, ∑ α, ∑ β, (z α * A l α γ) * (z' β * A l β γ) := Finset.sum_congr rfl fun γ _ => Finset.sum_mul_sum _ _ _ _
      _ = ∑ α, ∑ γ, ∑ β, (z α * A l α γ) * (z' β * A l β γ) := Finset.sum_comm
      _ = ∑ α, ∑ β, ∑ γ, (z α * A l α γ) * (z' β * A l β γ) := Finset.sum_congr rfl fun α _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun γ _ => by ring
  have f (l : Fin (k + 1)) : (if (l:ℕ) ≤ d then ∑ γ, beamer A z l γ * beamer A z' l γ else 0) = ∑ α, ∑ β, z α * (if (l:ℕ) ≤ d then ∑ γ, A l α γ * A l β γ else 0) * z' β := by
    split_ifs
    · exact e l
    · simp
  calc meet d (beamer A z) (beamer A z') = ∑ l : Fin (k + 1), ∑ α, ∑ β, z α * (if (l:ℕ) ≤ d then ∑ γ, A l α γ * A l β γ else 0) * z' β := Finset.sum_congr rfl fun l _ => f l
    _ = ∑ α, ∑ l : Fin (k + 1), ∑ β, z α * (if (l:ℕ) ≤ d then ∑ γ, A l α γ * A l β γ else 0) * z' β := Finset.sum_comm
    _ = ∑ α, ∑ β, ∑ l : Fin (k + 1), z α * (if (l:ℕ) ≤ d then ∑ γ, A l α γ * A l β γ else 0) * z' β := Finset.sum_congr rfl fun α _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by rw [trail_apply, Finset.mul_sum, Finset.sum_mul]
end lines

/-- **The data for the two frames.** -/
structure Hoist (r : Type) [Fintype r] [DecidableEq r] {k : ℕ} (s : Fin k → ℝ) (M : ℕ) (n₁ n₀ Z₁ Z₀ : Type) [Fintype n₁] [Fintype n₀] [Fintype Z₁] [Fintype Z₀]
    (Y T : Type) [MeasurableSpace Y] [MeasurableSpace T] where
  V : T → Matrix n₁ r ℝ
  U : T → Matrix n₀ r ℝ
  V_meas : ∀ x α, Measurable fun t => V t x α
  U_meas : ∀ x α, Measurable fun t => U t x α
  V_unit : ∀ t, (V t)ᵀ * V t = 1
  U_unit : ∀ t, (U t)ᵀ * U t = 1
  z : T → r → ℝ
  z_meas : ∀ α, Measurable fun t => z t α
  R : ℝ
  z_le : ∀ t α, |z t α| ≤ R
  pV : T → Coef Z₁ k
  pU : T → Coef Z₀ k
  pV_meas : Measurable pV
  pU_meas : Measurable pU
  v : ℝ
  v0 : 0 ≤ v
  pV_le : ∀ t, meet k (pV t) (pV t) ≤ v
  pU_le : ∀ t, meet k (pU t) (pU t) ≤ v
  A : Fin (k + 1) → Mat r
  Q : Mat r
  h : Pot Y r
  h0 : ∀ i, 0 < s i
  c : Bush (gauss (Bench M (n₁ ⊕ n₀) r (Z₁ ⊕ (Z₀ ⊕ r)))) k s
  ρ : Measure T
  ν : Measure Y
  [pρ : IsProbabilityMeasure ρ]
  [pν : IsProbabilityMeasure ν]

attribute [instance] Hoist.pρ Hoist.pν

namespace Hoist
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M : ℕ} {n₁ n₀ Z₁ Z₀ : Type} [Fintype n₁] [Fintype n₀] [Fintype Z₁] [Fintype Z₀]
  {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T] (S : Hoist r s M n₁ n₀ Z₁ Z₀ Y T)

/-- The marks. -/
abbrev Marks (_ : Hoist r s M n₁ n₀ Z₁ Z₀ Y T) : Type := Bench M (n₁ ⊕ n₀) r (Z₁ ⊕ (Z₀ ⊕ r))

/-- The first frame with zeros. -/
def up (t : T) : Matrix (n₁ ⊕ n₀) r ℝ := of fun x α => Sum.elim (fun x => S.V t x α) (fun _ => 0) x

/-- The second frame with zeros. -/
def dn (t : T) : Matrix (n₁ ⊕ n₀) r ℝ := of fun x α => Sum.elim (fun _ => 0) (fun x => S.U t x α) x

theorem up_meas (x : n₁ ⊕ n₀) (α : r) : Measurable fun t => S.up t x α := by
  rcases x with x | x
  · exact S.V_meas x α
  · exact measurable_const

theorem dn_meas (x : n₁ ⊕ n₀) (α : r) : Measurable fun t => S.dn t x α := by
  rcases x with x | x
  · exact measurable_const
  · exact S.U_meas x α

theorem up_mul (t t' : T) : (S.up t)ᵀ * S.up t' = (S.V t)ᵀ * S.V t' := by
  ext α β; simp [mul_apply, up, Fintype.sum_sum_type]

theorem dn_mul (t t' : T) : (S.dn t)ᵀ * S.dn t' = (S.U t)ᵀ * S.U t' := by
  ext α β; simp [mul_apply, dn, Fintype.sum_sum_type]

theorem up_dn (t t' : T) : (S.up t)ᵀ * S.dn t' = 0 := by
  ext α β; simp [mul_apply, up, dn, Fintype.sum_sum_type]

theorem dn_up (t t' : T) : (S.dn t)ᵀ * S.up t' = 0 := by
  ext α β; simp [mul_apply, up, dn, Fintype.sum_sum_type]

/-- The field in the first position. -/
def f1 (t : T) : Coef (Z₁ ⊕ (Z₀ ⊕ r)) k := coupled (S.pV t) (coupled 0 0)
/-- The field in the second position. -/
def f0 (t : T) : Coef (Z₁ ⊕ (Z₀ ⊕ r)) k := coupled 0 (coupled (S.pU t) (beamer S.A (S.z t)))

theorem beamer_meas : Measurable fun t => beamer S.A (S.z t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => Finset.measurable_fun_sum _ fun α _ => (S.z_meas α).mul_const _

theorem f1_meas : Measurable S.f1 := coupled_meas S.pV_meas (coupled_meas measurable_const measurable_const)
theorem f0_meas : Measurable S.f0 := coupled_meas measurable_const (coupled_meas S.pU_meas S.beamer_meas)

theorem f1_meet (d : ℕ) (t t' : T) : meet d (S.f1 t) (S.f1 t') = meet d (S.pV t) (S.pV t') := by
  rw [f1, f1, coupled_meet, coupled_meet, meet_zero_left, meet_zero_left, add_zero, add_zero]
theorem f0_meet (d : ℕ) (t t' : T) : meet d (S.f0 t) (S.f0 t') = meet d (S.pU t) (S.pU t') + bilin (S.z t) (trail S.A d) (S.z t') := by
  rw [f0, f0, coupled_meet, coupled_meet, meet_zero_left, zero_add, beamer_meet]
theorem f1_f0 (d : ℕ) (t t' : T) : meet d (S.f1 t) (S.f0 t') = 0 := by
  rw [f1, f0, coupled_meet, coupled_meet, meet_zero_right, meet_zero_left, meet_zero_left, add_zero, add_zero]

/-- The directions of the inputs. -/
def dir : ((Fin M × r) ⊕ Unit) × Bool → T → Coef S.Marks k
  | (.inl p, true), t => stripe p.1 p.2 (S.up t)
  | (.inl p, false), t => stripe p.1 p.2 (S.dn t)
  | (.inr _, true), t => far M (n₁ ⊕ n₀) r (S.f1 t)
  | (.inr _, false), t => far M (n₁ ⊕ n₀) r (S.f0 t)

theorem dir_meas (q) : Measurable (S.dir q) := by
  rcases q with ⟨p | p, _ | _⟩
  · exact stripe_meas S.dn_meas _ _
  · exact stripe_meas S.up_meas _ _
  · exact far_meas S.f0_meas
  · exact far_meas S.f1_meas

/-- A bound for the sizes. -/
def cap : ℝ := 1 + S.v + S.R ^ 2 * size1 (trail S.A k)

theorem cap_ge : 1 ≤ S.cap ∧ S.v + S.R ^ 2 * size1 (trail S.A k) ≤ S.cap ∧ S.v ≤ S.cap := by
  have a := S.v0
  have b := mul_nonneg (sq_nonneg S.R) (size1_nonneg (trail S.A k))
  refine ⟨?_, ?_, ?_⟩ <;> rw [cap] <;> linarith

/-- The correction. -/
def w (t : T) : ℝ := bilin (S.z t) S.Q (S.z t) / 2

theorem w_meas : Measurable S.w := by
  have h : Measurable fun t => bilin (S.z t) S.Q (S.z t) := bilin_meas S.z_meas S.z_meas (P := fun _ => S.Q) fun _ _ => measurable_const
  exact h.div_const 2
theorem w_le (t : T) : |S.w t| ≤ S.R ^ 2 * size1 S.Q := by
  have := bilin_le (S.z_le t) (S.z_le t) S.Q
  rw [w, abs_div, abs_two]
  linarith [abs_nonneg (bilin (S.z t) S.Q (S.z t))]

/-- **The exchange of the two frames.** -/
def swing (E : Finset (Fin M)) : Swing S.Marks k (Fin M → Y) T ((Fin M × r) ⊕ Unit) where
  H _ _ t := -S.w t
  H_meas := (S.w_meas.comp measurable_snd).neg
  e := S.R ^ 2 * size1 S.Q
  C := 0
  C0 := le_rfl
  grow _ _ t := by rw [abs_neg, zero_mul, add_zero]; exact S.w_le t
  dir := S.dir
  dir_meas := S.dir_meas
  orth d α β t t' := by
    rcases α with p | p <;> rcases β with q | q <;> simp only [dir]
    · rw [stripe_meet, up_dn]; simp
    · exact stripe_far _ _ _ _ _
    · exact far_stripe _ _ _ _ _
    · rw [far_meet, f1_f0]
  v := S.cap
  v_le q t := by
    obtain ⟨a, b, c⟩ := S.cap_ge
    rcases q with ⟨p | p, _ | _⟩ <;> simp only [dir]
    · rw [stripe_meet, if_pos rfl, dn_mul, S.U_unit, one_apply_eq]; exact a
    · rw [stripe_meet, if_pos rfl, up_mul, S.V_unit, one_apply_eq]; exact a
    · rw [far_meet, f0_meet]
      exact (add_le_add (S.pU_le t) ((le_abs_self _).trans (bilin_le (S.z_le t) (S.z_le t) _))).trans b
    · rw [far_meet, f1_meet]; exact (S.pV_le t).trans c
  calm _ _ _ _ _ _ _ := rfl
  f := rowsum S.h E
  f1 := rowsum1 S.h E
  f2 := rowsum2 S.h E
  f_meas := rowsum_meas _ _
  f1_meas := rowsum1_meas _ _
  f2_meas := rowsum2_meas _ _
  der1 := rowsum_der _ _
  der2 := rowsum_der2 _ _
  b := E.card * S.h.b
  f_zero y := by
    rw [rowsum, Pi.zero_apply, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => S.h.f_le _ _).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  L := S.h.L + 1 + S.R ^ 2 * size1 S.Q
  L0 := by have := S.h.L0; have := mul_nonneg (sq_nonneg S.R) (size1_nonneg S.Q); linarith
  f1_le α y x := by
    have l := S.h.L0
    have q := mul_nonneg (sq_nonneg S.R) (size1_nonneg S.Q)
    rcases α with p | p <;> simp only [rowsum1]
    · split_ifs
      · exact (S.h.f1_le _ _ _).trans (by linarith)
      · rw [abs_zero]; linarith
    · rw [abs_one]; linarith
  f2_le α β y x := by
    have l := S.h.L0
    have q := mul_nonneg (sq_nonneg S.R) (size1_nonneg S.Q)
    have z : |(0:ℝ)| ≤ S.h.L + 1 + S.R ^ 2 * size1 S.Q := by rw [abs_zero]; linarith
    rcases α with p | p <;> rcases β with q | q <;> simp only [rowsum2]
    · split_ifs
      · exact (S.h.f2_le _ _ _ _).trans (by linarith)
      · exact z
    all_goals exact z
  w := S.w
  w_meas := S.w_meas
  w_le t := (S.w_le t).trans (by linarith [S.h.L0])

/-- The frame at an angle. -/
def mix (θ : ℝ) (t : T) : Matrix (n₁ ⊕ n₀) r ℝ := Real.sin θ • S.up t + Real.cos θ • S.dn t

theorem mix_mul (θ : ℝ) (t t' : T) : (S.mix θ t)ᵀ * S.mix θ t' = Real.sin θ ^ 2 • ((S.V t)ᵀ * S.V t') + Real.cos θ ^ 2 • ((S.U t)ᵀ * S.U t') := by
  rw [mix, mix, transpose_add, transpose_smul, transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, up_mul, dn_mul, up_dn, dn_up, smul_zero, add_zero, zero_add, smul_smul, ← sq]

theorem mix_unit (θ : ℝ) (t : T) : (S.mix θ t)ᵀ * S.mix θ t = 1 := by
  rw [mix_mul, S.V_unit, S.U_unit, ← add_smul, Real.sin_sq_add_cos_sq, one_smul]

/-- The rest of the energy at an angle. -/
def tide (θ : ℝ) (m : Coef (Z₁ ⊕ (Z₀ ⊕ r)) k) (t : T) : ℝ := -S.w t + (Real.sin θ * pair (S.f1 t) m + Real.cos θ * pair (S.f0 t) m) + Real.sin θ ^ 2 * S.w t

/-- **The system at an angle**, as a system of rows. -/
def band (θ : ℝ) : Band r s M (n₁ ⊕ n₀) (Z₁ ⊕ (Z₀ ⊕ r)) Y T where
  F := S.mix θ
  F_meas x α := ((S.up_meas x α).const_mul _).add ((S.dn_meas x α).const_mul _)
  unit := S.mix_unit θ
  h := S.h
  W := S.tide θ
  W_meas := by
    have a := (pair_form S.f1_meas).const_mul (Real.sin θ)
    have b := (pair_form S.f0_meas).const_mul (Real.cos θ)
    have w : Measurable fun q : Coef (Z₁ ⊕ (Z₀ ⊕ r)) k × T => S.w q.2 := S.w_meas.comp measurable_snd
    exact (w.neg.add (a.add b)).add (w.const_mul _)
  e := 2 * (S.R ^ 2 * size1 S.Q)
  K := √S.cap + √S.cap
  K0 := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  W_le m t := by
    obtain ⟨-, b, c⟩ := S.cap_ge
    have b1 : ∀ l i, |S.f1 t l i| ≤ √S.cap := fun l i => (coef_sq_le _ l i).trans (Real.sqrt_le_sqrt (by rw [f1_meet]; exact (S.pV_le t).trans c))
    have b0 : ∀ l i, |S.f0 t l i| ≤ √S.cap := fun l i => (coef_sq_le _ l i).trans (Real.sqrt_le_sqrt (by
      rw [f0_meet]; exact (add_le_add (S.pU_le t) ((le_abs_self _).trans (bilin_le (S.z_le t) (S.z_le t) _))).trans b))
    have h1 : |Real.sin θ * pair (S.f1 t) m| ≤ √S.cap * ∑ l, mass1 (m l) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)).trans (pair_bound b1 m)
    have h0 : |Real.cos θ * pair (S.f0 t) m| ≤ √S.cap * ∑ l, mass1 (m l) := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)).trans (pair_bound b0 m)
    have h2 : |Real.sin θ ^ 2 * S.w t| ≤ S.R ^ 2 * size1 S.Q := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_sq_le_one θ)).trans (S.w_le t)
    have h3 : |-S.w t| ≤ S.R ^ 2 * size1 S.Q := by rw [abs_neg]; exact S.w_le t
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 ((abs_add_le _ _).trans (add_le_add h1 h0)))) h2).trans (le_of_eq (by ring)))
  h0 := S.h0
  c := S.c
  ρ := S.ρ
  ν := S.ν

theorem swing_feed (E : Finset (Fin M)) (θ : ℝ) (t : T) (m : Coef S.Marks k) (i : Fin M) (α : r) : (S.swing E).feed θ (.inl (i, α)) t m = pair ((S.band θ).ray i α t) m := by
  change Real.sin θ * pair (stripe i α (S.up t)) m + Real.cos θ * pair (stripe i α (S.dn t)) m = pair (stripe i α (S.mix θ t)) m
  rw [stripe_pair, stripe_pair, stripe_pair, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [mix, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem swing_full (E : Finset (Fin M)) (θ : ℝ) : (S.swing E).full θ = (S.band θ).H E := by
  funext z t
  have a : (S.swing E).feed θ (.inr ()) t (Fin.cons z.1.2 z.2) = Real.sin θ * pair (S.f1 t) (fun l x => (Fin.cons z.1.2 z.2 : Coef S.Marks k) l (.inr (.inr x))) +
      Real.cos θ * pair (S.f0 t) (fun l x => (Fin.cons z.1.2 z.2 : Coef S.Marks k) l (.inr (.inr x))) := by
    change Real.sin θ * pair (far _ _ _ (S.f1 t)) _ + Real.cos θ * pair (far _ _ _ (S.f0 t)) _ = _
    rw [far_pair, far_pair]
  change -S.w t + (∑ i ∈ E, S.h.f (z.1.1 i) (fun α => (S.swing E).feed θ (.inl (i, α)) t (Fin.cons z.1.2 z.2)) + (S.swing E).feed θ (.inr ()) t (Fin.cons z.1.2 z.2) + Real.sin θ ^ 2 * S.w t) =
    (-S.w t + _ + _) + ∑ i ∈ E, S.h.f (z.1.1 i) (fun α => pair ((S.band θ).ray i α t) (Fin.cons z.1.2 z.2))
  simp only [swing_feed, a]
  ring

variable [MeasurableSpace r] [MeasurableSingletonClass r]

theorem swing_mean (E : Finset (Fin M)) (θ : ℝ) (n : ℕ) (Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × T) → ℝ) :
    (S.swing E).mean S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ n Φ = (S.band θ).av E n Φ := by
  rw [Swing.mean, S.swing_full]; rfl

theorem swing_level (E : Finset (Fin M)) (θ : ℝ) : (S.swing E).level S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ = (S.band θ).level E := by
  rw [Swing.level, S.swing_full]; rfl

/-- The difference of the overlaps. -/
def shift (t t' : T) : Mat r := (S.V t)ᵀ * S.V t' - (S.U t)ᵀ * S.U t'

/-- The difference of the covariances of the perturbations. -/
def drag (d : ℕ) (t t' : T) : ℝ := meet d (S.pV t) (S.pV t') - meet d (S.pU t) (S.pU t')

/-- The term of the rows at a pair of states. -/
def cross (θ : ℝ) (E : Finset (Fin M)) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (x x' : S.c.J × T) : ℝ :=
  ∑ i ∈ E, ∑ α, ∑ β, S.h.f1 α (ω.1.1 i) ((S.band θ).input i ω x) * S.shift x.2 x'.2 α β * S.h.f1 β (ω.1.1 i) ((S.band θ).input i ω x')

theorem jump_row (E : Finset (Fin M)) (d : ℕ) (t t' : T) (i j : Fin M) (α β : r) : (S.swing E).jump d t t' (.inl (i, α)) (.inl (j, β)) = if j = i then S.shift t t' α β else 0 := by
  change meet d (stripe i α (S.up t)) (stripe j β (S.up t')) - meet d (stripe i α (S.dn t)) (stripe j β (S.dn t')) = _
  rw [stripe_meet, stripe_meet, up_mul, dn_mul]
  by_cases h : i = j
  · rw [if_pos h, if_pos h, if_pos h.symm]; rfl
  · rw [if_neg h, if_neg h, if_neg (Ne.symm h), sub_zero]

theorem jump_unit (E : Finset (Fin M)) (d : ℕ) (t t' : T) : (S.swing E).jump d t t' (.inr ()) (.inr ()) = S.drag d t t' - bilin (S.z t) (trail S.A d) (S.z t') := by
  change meet d (far _ _ _ (S.f1 t)) (far _ _ _ (S.f1 t')) - meet d (far _ _ _ (S.f0 t)) (far _ _ _ (S.f0 t')) = _
  rw [far_meet, far_meet, f1_meet, f0_meet, drag]; ring

theorem jump_l (E : Finset (Fin M)) (d : ℕ) (t t' : T) (p : Fin M × r) (q : Unit) : (S.swing E).jump d t t' (.inl p) (.inr q) = 0 := by
  change meet d (stripe _ _ _) (far _ _ _ (S.f1 t')) - meet d (stripe _ _ _) (far _ _ _ (S.f0 t')) = _
  rw [stripe_far, stripe_far, sub_zero]

theorem jump_r (E : Finset (Fin M)) (d : ℕ) (t t' : T) (p : Fin M × r) (q : Unit) : (S.swing E).jump d t t' (.inr q) (.inl p) = 0 := by
  change meet d (far _ _ _ (S.f1 t)) (stripe _ _ _) - meet d (far _ _ _ (S.f0 t)) (stripe _ _ _) = _
  rw [far_stripe, far_stripe, sub_zero]

theorem swing_duet (E : Finset (Fin M)) (θ : ℝ) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (x x' : S.c.J × T) :
    (S.swing E).duet S.c θ ω x x' = S.cross θ E ω x x' + (S.drag (S.c.dist x.1 x'.1) x.2 x'.2 - bilin (S.z x.2) (trail S.A (S.c.dist x.1 x'.1)) (S.z x'.2)) := by
  have e (x : S.c.J × T) (i : Fin M) : (fun α => (S.swing E).feed θ (.inl (i, α)) x.2 (marks S.c ω x.1)) = (S.band θ).input i ω x := funext fun α => S.swing_feed E θ x.2 _ i α
  have f (x : S.c.J × T) (i : Fin M) (α : r) : (S.swing E).f1 (.inl (i, α)) ω.1.1 (fun α => (S.swing E).feed θ α x.2 (marks S.c ω x.1)) = if i ∈ E then S.h.f1 α (ω.1.1 i) ((S.band θ).input i ω x) else 0 := by
    change (if i ∈ E then S.h.f1 α (ω.1.1 i) (fun α => (S.swing E).feed θ (.inl (i, α)) x.2 (marks S.c ω x.1)) else 0) = _
    rw [e]
  have g (x : S.c.J × T) : (S.swing E).f1 (.inr ()) ω.1.1 (fun α => (S.swing E).feed θ α x.2 (marks S.c ω x.1)) = 1 := rfl
  rw [Swing.duet, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, jump_l, jump_r, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Finset.univ_unique, Finset.sum_singleton]
  rw [show (default : Unit) = () from rfl, g, g, S.jump_unit, Fintype.sum_prod_type, cross, one_mul, mul_one]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ E), Finset.filter_univ_mem,
    Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬i ∈ E) fun i hi => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun q _ => by rw [f, if_neg (Finset.mem_filter.mp hi).2, zero_mul, zero_mul], add_zero]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => Finset.sum_eq_zero fun β _ => by rw [S.jump_row, if_neg hj, mul_zero, zero_mul]) (by simp)]
  exact Finset.sum_congr rfl fun β _ => by rw [f, f, if_pos hi, if_pos hi, S.jump_row, if_pos rfl]

theorem swing_solo (E : Finset (Fin M)) (θ : ℝ) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (x : S.c.J × T) :
    (S.swing E).solo S.c θ ω x = bilin (S.z x.2) (S.Q - trail S.A k) (S.z x.2) + S.drag k x.2 x.2 := by
  have d : S.c.dist x.1 x.1 = k := Stir.top S.c x.1
  have sh (α β : r) : S.shift x.2 x.2 α β = 0 := by rw [shift, S.V_unit, S.U_unit, sub_self]; rfl
  have w : (S.swing E).w x.2 = bilin (S.z x.2) S.Q (S.z x.2) / 2 := rfl
  have j0 (p q : Fin M × r) : (S.swing E).jump k x.2 x.2 (.inl p) (.inl q) = 0 := by rw [S.jump_row, sh, ite_self]
  have c0 : S.cross θ E ω x x = 0 := Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => by rw [sh, mul_zero, zero_mul]
  rw [Swing.solo, S.swing_duet, w, d, c0, Finset.sum_eq_zero]
  · rw [bilin_sub]; ring
  · intro α _
    refine Finset.sum_eq_zero fun β _ => ?_
    rcases α with p | p <;> rcases β with q | q
    · rw [j0, zero_mul]
    all_goals exact mul_zero _

/-- **The rate of change.** -/
theorem flow_eq (E : Finset (Fin M)) (θ : ℝ) : (S.swing E).flow S.c S.ρ (Measure.pi fun _ : Fin M => S.ν) θ =
    (S.band θ).av E 1 (fun _ x => bilin (S.z (x 0).2) (S.Q - trail S.A k) (S.z (x 0).2) + S.drag k (x 0).2 (x 0).2) -
      (S.band θ).av E 2 fun ω x => S.cross θ E ω (x 0) (x 1) + (S.drag (S.c.dist (x 0).1 (x 1).1) (x 0).2 (x 1).2 - bilin (S.z (x 0).2) (trail S.A (S.c.dist (x 0).1 (x 1).1)) (S.z (x 1).2)) := by
  rw [Swing.flow, S.swing_mean, S.swing_mean]
  simp only [S.swing_solo, S.swing_duet]
  rfl
end Hoist
end Projection.Gibbs
#print axioms Projection.Gibbs.Hoist.flow_eq
