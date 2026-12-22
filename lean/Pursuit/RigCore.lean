import Pursuit.Rig
/-! **The interpolating systems are finite systems in the sense of `Core`.** Bounds for the growth in
the marks, the change in one row, and the dependence on the marks at the root. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

section state
variable (N : ℕ) (r : Type) [Fintype r] [DecidableEq r]

/-- The state space: matrices with orthonormal columns. -/
def St : Type := {U : Fin N → r → ℝ // (of U)ᵀ * of U = 1}

instance : MeasurableSpace (St N r) := inferInstanceAs (MeasurableSpace {U : Fin N → r → ℝ // (of U)ᵀ * of U = 1})

theorem frames_closed : IsClosed {U : Fin N → r → ℝ | (of U)ᵀ * of U = 1} := by
  have c : Continuous fun U : Fin N → r → ℝ => (of U)ᵀ * of U := by
    refine continuous_matrix fun i j => ?_
    simp only [mul_apply, transpose_apply, of_apply]
    fun_prop
  exact isClosed_eq c continuous_const

instance : StandardBorelSpace (St N r) := (frames_closed N r).measurableSet.standardBorel

variable {N r}

/-- The matrix of a state. -/
def fr (u : St N r) : Matrix (Fin N) r ℝ := of u.1

theorem fr_unit (u : St N r) : (fr u)ᵀ * fr u = 1 := u.2

theorem fr_meas (a : Fin N) (i : r) : Measurable fun u : St N r => fr u a i :=
  (measurable_pi_apply i).comp ((measurable_pi_apply a).comp measurable_subtype_coe)
end state

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} (P : Rig r k) {M N : ℕ} {X : Type} [Fintype X] {Y : Type} [MeasurableSpace Y]

/-- The energy is measurable in all its variables. -/
theorem net_meas (h : Pot Y r) (E : Finset (Fin M)) :
    Measurable fun q : (ℝ × ((Fin M → Y) × Coef (Site M N r X) k)) × St N r => P.net X q.1.1 h E q.1.2.1 q.1.2.2 (fr q.2) := by
  have mm (l : Fin (k + 1)) (x : Site M N r X) : Measurable fun q : (ℝ × ((Fin M → Y) × Coef (Site M N r X) k)) × St N r => q.1.2.2 l x :=
    (measurable_pi_apply x).comp ((measurable_pi_apply l).comp measurable_fst.snd.snd)
  have mu (a : Fin N) (i : r) : Measurable fun q : (ℝ × ((Fin M → Y) × Coef (Site M N r X) k)) × St N r => fr q.2 a i := (fr_meas a i).comp measurable_snd
  have mt : Measurable fun q : (ℝ × ((Fin M → Y) × Coef (Site M N r X) k)) × St N r => q.1.1 := measurable_fst.fst
  simp only [net, row_pair, fld_pair]
  refine Measurable.add (Finset.measurable_fun_sum _ fun i _ => ?_) ?_
  · have a : Measurable fun q : (ℝ × ((Fin M → Y) × Coef (Site M N r X) k)) × St N r => fun α =>
        Real.sin q.1.1 * ∑ a, fr q.2 a α * q.1.2.2 0 (.inl (i, a)) + Real.cos q.1.1 * ∑ l, ∑ β, P.B l α β * q.1.2.2 l (.inr (.inl (i, β))) :=
      measurable_pi_lambda _ fun α => (mt.sin.mul (Finset.measurable_fun_sum _ fun a _ => (mu a α).mul (mm _ _))).add
        (mt.cos.mul (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun β _ => (mm _ _).const_mul _))
    exact h.f_meas.comp (((measurable_pi_apply i).comp measurable_fst.snd.fst).prodMk a)
  · refine mt.cos.mul ((Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun β _ => Measurable.mul ?_ (mm _ _)).const_mul _)
    simp only [mul_apply]
    exact Finset.measurable_fun_sum _ fun γ _ => (mu a γ).mul_const _

/-- The total of the path of the linear field. -/
def vol : ℝ := (trail P.A k).trace

theorem vol_nonneg : 0 ≤ P.vol := by
  rw [vol, trail_top, trace_sum]
  refine Finset.sum_nonneg fun l _ => ?_
  rw [trace]
  refine Finset.sum_nonneg fun α _ => ?_
  rw [diag_apply, mul_apply]
  exact Finset.sum_nonneg fun β _ => mul_self_nonneg _

theorem fld_size (θ : ℝ) (u : St N r) : meet k (P.fld X M θ (fr u)) (P.fld X M θ (fr u)) ≤ N * P.vol := by
  rw [fld_meet, fr_unit, Matrix.mul_one]
  exact mul_le_of_le_one_left (mul_nonneg (Nat.cast_nonneg _) P.vol_nonneg) (Real.cos_sq_le_one θ)

theorem row_diag (θ : ℝ) (u : St N r) (i : Fin M) (α β : r) : meet k (P.row X M θ (fr u) i α) (P.row X M θ (fr u) i β) = (1 : Mat r) α β := by
  rw [row_meet, fr_unit, trail_top, P.full, ← add_mul, Real.sin_sq_add_cos_sq, one_mul]

theorem level_zero {ι : Type} [Fintype ι] (t : Coef ι k) : ∑ x, t 0 x ^ 2 ≤ meet k t t := by
  rw [meet_top, pair]
  simp only [← sq]
  exact Finset.single_le_sum (f := fun m => ∑ i, t m i ^ 2) (fun m _ => Finset.sum_nonneg fun i _ => sq_nonneg _) (Finset.mem_univ 0)

theorem pair_diff {ι : Type} [Fintype ι] (t m m' : Coef ι k) (h : ∀ l, l ≠ 0 → m l = m' l) : pair t m - pair t m' = ∑ x, t 0 x * (m 0 - m' 0) x := by
  rw [pair, pair, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0]
  · rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [Pi.sub_apply, mul_sub]
  · intro l _ hl
    rw [h l hl, sub_self]
  · simp

/-- The size of the marks at the root that belong to one row. -/
def share (i : Fin M) (v : Site M N r X → ℝ) : ℝ := √(∑ a, v (.inl (i, a)) ^ 2 + ∑ β, v (.inr (.inl (i, β))) ^ 2)

theorem share_sum (v : Site M N r X → ℝ) : ∑ i, share i v ^ 2 ≤ len v ^ 2 := by
  have p (i : Fin M) : 0 ≤ ∑ a, v (.inl (i, a)) ^ 2 + ∑ β, v (.inr (.inl (i, β))) ^ 2 := add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [len, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [share, Real.sq_sqrt (p _), Finset.sum_add_distrib]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact add_le_add le_rfl (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem row_root (θ : ℝ) (u : St N r) (i : Fin M) (α : r) (v : Site M N r X → ℝ) : |∑ x, P.row X M θ (fr u) i α 0 x * v x| ≤ share i v := by
  let p : Fin N ⊕ r → ℝ := Sum.elim (fun a => Real.sin θ * fr u a α) fun β => Real.cos θ * P.B 0 α β
  let q : Fin N ⊕ r → ℝ := Sum.elim (fun a => v (.inl (i, a))) fun β => v (.inr (.inl (i, β)))
  have e (w : Site M N r X → ℝ) : ∑ x, P.row X M θ (fr u) i α 0 x * w x = ∑ x, p x * (Sum.elim (fun a => w (.inl (i, a))) (fun β => w (.inr (.inl (i, β)))) : Fin N ⊕ r → ℝ) x := by
    simp only [Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, p]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have one : ∑ x, p x ^ 2 ≤ 1 := by
    have a := level_zero (P.row X M θ (fr u) i α)
    rw [P.row_diag, one_apply_eq] at a
    refine le_trans (le_of_eq ?_) a
    simp only [sq]
    rw [e]
    refine Finset.sum_congr rfl fun x _ => ?_
    rcases x with x | x <;> simp [p, row]
  rw [e, share]
  refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ p q).trans ?_)
  refine (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) one).trans (le_of_eq ?_)
  rw [Fintype.sum_sum_type]; rfl

theorem net_grow (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (m : Coef (Site M N r X) k) (u : St N r) :
    |P.net X θ h E y m (fr u)| ≤ M * h.b + √(N * P.vol) * ∑ l, mass1 (m l) := by
  refine (abs_add_le _ _).trans (add_le_add ?_ (pair_bound (fun l x => ?_) m))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h.f_le _ _).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ h.b0
    exact_mod_cast (Finset.card_le_univ E).trans (le_of_eq (Fintype.card_fin M))
  · exact (coef_sq_le _ l x).trans (Real.sqrt_le_sqrt (P.fld_size θ u))

theorem net_root (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (m m' : Coef (Site M N r X) k) (u : St N r) (hm : ∀ l, l ≠ 0 → m l = m' l) :
    |P.net X θ h E y m (fr u) - P.net X θ h E y m' (fr u)| ≤ (Fintype.card r * h.L * √M + √(N * P.vol)) * len (m 0 - m' 0) := by
  set v := m 0 - m' 0 with hv
  have l0 : 0 ≤ len v := Real.sqrt_nonneg _
  have c0 : 0 ≤ Fintype.card r * h.L := mul_nonneg (Nat.cast_nonneg _) h.L0
  have a : |∑ i ∈ E, h.f (y i) (fun α => pair (P.row X M θ (fr u) i α) m) - ∑ i ∈ E, h.f (y i) fun α => pair (P.row X M θ (fr u) i α) m'| ≤ Fintype.card r * h.L * √M * len v := by
    rw [← Finset.sum_sub_distrib]
    have b (i : Fin M) : |h.f (y i) (fun α => pair (P.row X M θ (fr u) i α) m) - h.f (y i) fun α => pair (P.row X M θ (fr u) i α) m'| ≤ Fintype.card r * h.L * share i v :=
      h.lip (y i) (fun α => by rw [pair_diff _ _ _ hm]; exact P.row_root θ u i α v) (Real.sqrt_nonneg _)
    have s : ∑ i : Fin M, share i v ≤ √M * len v := by
      have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin M => (1:ℝ)) fun i => share i v
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at cs
      refine (Real.le_sqrt_of_sq_le (cs.trans (mul_le_mul_of_nonneg_left (share_sum v) (Nat.cast_nonneg _)))).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq l0]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => b i).trans ?_)
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun i _ _ => mul_nonneg c0 (Real.sqrt_nonneg _)).trans ?_
    exact (le_of_eq (Finset.mul_sum _ _ _).symm).trans ((mul_le_mul_of_nonneg_left s c0).trans (le_of_eq (by ring)))
  have b : |pair (P.fld X M θ (fr u)) m - pair (P.fld X M θ (fr u)) m'| ≤ √(N * P.vol) * len v := by
    rw [pair_diff _ _ _ hm, len, ← Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) P.vol_nonneg)]
    refine Real.abs_le_sqrt ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ((level_zero _).trans (P.fld_size θ u)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
  rw [net, net, add_sub_add_comm, add_mul]
  exact (abs_add_le _ _).trans (add_le_add a b)

theorem net_rows (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (i : Fin M) (z : Y) (m : Coef (Site M N r X) k) (U : Matrix (Fin N) r ℝ) :
    |P.net X θ h E (Function.update y i z) m U - P.net X θ h E y m U| ≤ 2 * h.b := by
  rw [net, net, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  have z0 (j : Fin M) (hj : j ≠ i) : h.f (Function.update y i z j) (fun α => pair (P.row X M θ U j α) m) - h.f (y j) (fun α => pair (P.row X M θ U j α) m) = 0 := by
    rw [Function.update_of_ne hj, sub_self]
  by_cases hi : i ∈ E
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => z0 j hj]
    refine (abs_sub _ _).trans ?_
    linarith [h.f_le (Function.update y i z i) fun α => pair (P.row X M θ U i α) m, h.f_le (y i) fun α => pair (P.row X M θ U i α) m]
  · rw [Finset.sum_eq_zero fun j hj => z0 j fun e => hi (e ▸ hj), abs_zero]
    linarith [h.b0]

/-- **The system before it is perturbed.** -/
def core (X : Type) [Fintype X] (N : ℕ) (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) : Core (Site M N r X) k Y M (St N r) where
  B y m u := P.net X θ h E y m (fr u)
  B_meas := by
    have c := (P.net_meas (N := N) (X := X) h E).comp (((measurable_const.prodMk measurable_fst).prodMk measurable_snd : Measurable fun q : ((Fin M → Y) × Coef (Site M N r X) k) × St N r => ((θ, q.1), q.2)))
    exact c
  a := M * h.b
  C := √(N * P.vol)
  C0 := Real.sqrt_nonneg _
  grow := P.net_grow θ h E
  r := 2 * h.b + 1
  r_pos := by linarith [h.b0]
  rows y i z m u := (P.net_rows θ h E y i z m _).trans (by linarith)
  L := Fintype.card r * h.L * √M + √(N * P.vol) + 1
  L_pos := by
    have := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card r)) h.L0) (Real.sqrt_nonneg (M:ℝ))
    linarith [Real.sqrt_nonneg (N * P.vol)]
  root y m m' u hm := (P.net_root θ h E y m m' u hm).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
end Rig
end Projection.Gibbs
#print axioms Projection.Gibbs.Rig.net_meas
#print axioms Projection.Gibbs.Rig.net_root
#print axioms Projection.Gibbs.Rig.core
