import Pursuit.OneTree
import Pursuit.GramPoly
/-! **The perturbations of a finite system.** Each product of kernels is realized by Gaussian marks of
its own on the levels of the tree, so that its covariance is a chosen multiple of the kernel. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered

section weights
variable {k : ℕ} (s : Fin k → ℝ)

/-- The part of a power of the tree overlap that is due to one level. -/
def step (n : ℕ) : ℕ → ℝ
  | 0 => code s 0 ^ n
  | m + 1 => code s (m + 1) ^ n - code s m ^ n

theorem step_sum (n d : ℕ) : ∑ m ∈ Finset.range (d + 1), step s n m = code s d ^ n := by
  induction d with
  | zero => simp [step]
  | succ d ih => rw [Finset.sum_range_succ, ih, step]; ring

theorem step_level (n : ℕ) {d : ℕ} (hd : d ≤ k) : ∑ m : Fin (k + 1), (if (m:ℕ) ≤ d then step s n m else 0) = code s d ^ n := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ≤ d then step s n m else 0) (k + 1), ← step_sum, ← Finset.sum_filter]
  congr 1
  ext m; simp only [Finset.mem_filter, Finset.mem_range]; omega

variable {s}

theorem code_nonneg (h0 : ∀ i, 0 < s i) (d : ℕ) : 0 ≤ code s d := by
  rcases d with _ | d
  · exact le_rfl
  · simp only [code, extend]
    split_ifs
    · exact (h0 _).le
    · exact le_rfl

theorem code_le (h1 : ∀ i, s i < 1) (d : ℕ) : code s d ≤ 1 := by
  rcases d with _ | d
  · exact zero_le_one
  · simp only [code, extend]
    split_ifs
    · exact (h1 _).le
    · exact zero_le_one

theorem step_nonneg (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (n : ℕ) (m : Fin (k + 1)) : 0 ≤ step s n m := by
  obtain ⟨m, h⟩ := m
  rcases m with _ | m
  · exact pow_nonneg (code_nonneg h0 0) n
  · exact sub_nonneg.mpr (pow_le_pow_left₀ (code_nonneg h0 m) (code_mono h0 hm (show m ≤ k by omega) (show m + 1 ≤ k by omega) m.le_succ) n)
end weights

/-- A finite system before it is perturbed. -/
structure Core (ι : Type) [Fintype ι] (k : ℕ) (Y : Type) [MeasurableSpace Y] (M : ℕ) (U : Type) [MeasurableSpace U] where
  B : (Fin M → Y) → Coef ι k → U → ℝ
  B_meas : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => B q.1.1 q.1.2 q.2
  a : ℝ
  C : ℝ
  C0 : 0 ≤ C
  grow : ∀ y m u, |B y m u| ≤ a + C * ∑ l, mass1 (m l)
  r : ℝ
  r_pos : 0 < r
  rows : ∀ y i z m u, |B (Function.update y i z) m u - B y m u| ≤ r
  L : ℝ
  L_pos : 0 < L
  root : ∀ y m m' u, (∀ l, l ≠ 0 → m l = m' l) → |B y m u - B y m' u| ≤ L * len (m 0 - m' 0)

variable {r : Type} [Fintype r] {N : ℕ} {U : Type} [MeasurableSpace U] {F : U → Matrix (Fin N) r ℝ} (hF : ∀ a i, Measurable fun u => F u a i)

section vectors
variable [DecidableEq r]

variable (N) in
/-- The marks used for one kernel. -/
def Slot (l : List (Name r)) : Type := (spins_sgram N l).choose

instance (l : List (Name r)) : Fintype (Slot N l) := (spins_sgram N l).choose_spec.choose

/-- The vector of a matrix for one kernel. -/
def ray (l : List (Name r)) : Matrix (Fin N) r ℝ → Slot N l → ℝ := (spins_sgram N l).choose_spec.choose_spec.choose

theorem ray_smooth (l : List (Name r)) : ContDiff ℝ 1 (ray (N := N) l) := (spins_sgram N l).choose_spec.choose_spec.choose_spec.1

theorem ray_eq (l : List (Name r)) (A B : Matrix (Fin N) r ℝ) : ∑ i, ray l A i * ray l B i = spins l (overlap A B) :=
  ((spins_sgram N l).choose_spec.choose_spec.choose_spec.2 A B).symm

/-- The vector of a state for one kernel. -/
def vec (F : U → Matrix (Fin N) r ℝ) (l : List (Name r)) (u : U) : Slot N l → ℝ := ray l (F u)

include hF in
theorem vec_meas (l : List (Name r)) : Measurable (vec F l) := by
  have c : Continuous fun f : Fin N → r → ℝ => ray l (of f) := (ray_smooth (N := N) l).continuous
  have m : Measurable fun u => (fun a i => F u a i : Fin N → r → ℝ) := measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun i => hF a i
  exact c.measurable.comp m

omit [MeasurableSpace U] in
theorem vec_eq (l : List (Name r)) (u u' : U) : ∑ i, vec F l u i * vec F l u' i = spins l (overlap (F u) (F u')) := ray_eq l _ _
end vectors

variable {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ}

/-- The size of a kernel at two states of one leaf that agree. -/
def peak [DecidableEq r] (s : Fin k → ℝ) (l : List (Name r)) : ℝ := code s k ^ trees l * spins l (1 : Mat r)

variable [DecidableEq r]

/-- The direction of the marks for each kernel. -/
def dirs (F : U → Matrix (Fin N) r ℝ) (ι : Type) (s : Fin k → ℝ) (l : J → List (Name r)) (w : J → ℝ) (j : J) (u : U) : Coef (ι ⊕ Σ i, Slot N (l i)) k := fun m =>
  Sum.elim (fun _ => 0) fun p => if p.1 = j then √(w j * step s (trees (l j)) m) * vec F (l p.1) u p.2 else 0

include hF in
theorem dirs_meas (l : J → List (Name r)) (w : J → ℝ) (j : J) : Measurable (dirs F ι s l w j) := by
  refine measurable_pi_lambda _ fun m => measurable_pi_lambda _ fun p => ?_
  rcases p with p | p
  · exact measurable_const
  · simp only [dirs, Sum.elim_inr]
    split_ifs
    · exact ((measurable_pi_apply p.2).comp (vec_meas hF (l p.1))).const_mul _
    · exact measurable_const

theorem dirs_kern (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (l : J → List (Name r)) {w : J → ℝ} (hw : ∀ j, 0 ≤ w j) (j : J) {d : ℕ} (hd : d ≤ k) (u u' : U) :
    meet d (dirs F ι s l w j u) (dirs F ι s l w j u') = w j * mono (l j) (overlap (F u) (F u'), code s d) := by
  have e (m : Fin (k + 1)) : ∑ i, dirs F ι s l w j u m i * dirs F ι s l w j u' m i = w j * step s (trees (l j)) m * spins (l j) (overlap (F u) (F u')) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, Finset.sum_eq_single j]
    · simp only [dirs, Sum.elim_inl, Sum.elim_inr, if_true, mul_zero, Finset.sum_const_zero, zero_add]
      rw [← vec_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt (mul_nonneg (hw j) (step_nonneg h0 hm (trees (l j)) m))
      linear_combination (vec F (l j) u i * vec F (l j) u' i) * this
    · intro i _ hi
      simp [dirs, hi]
    · simp
  simp only [meet, e]
  rw [mono_split, ← step_level s _ hd]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

theorem dirs_orth (l : J → List (Name r)) (w : J → ℝ) {j j' : J} (h : j ≠ j') (d : ℕ) (u u' : U) :
    meet d (dirs F ι s l w j u) (dirs F ι s l w j' u') = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with p | p
    · simp [dirs]
    · simp only [dirs, Sum.elim_inr]
      split_ifs with a b
      · exact absurd (a.symm.trans b) h
      all_goals ring
  · rfl

theorem coef_sq_le {κ : Type} [Fintype κ] (t : Coef κ k) (m : Fin (k + 1)) (i : κ) : |t m i| ≤ √(meet k t t) := by
  refine Real.abs_le_sqrt ?_
  rw [meet_top, pair]
  have a (m : Fin (k + 1)) : 0 ≤ ∑ i, t m i * t m i := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  rw [sq]
  exact (Finset.single_le_sum (f := fun i => t m i * t m i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (f := fun m => ∑ i, t m i * t m i) (fun m _ => a m) (Finset.mem_univ m))

variable {Y : Type} [MeasurableSpace Y] {M : ℕ}

/-- **The perturbed system.** The sizes `V` of the perturbations are chosen. -/
def Core.stir (S : Core ι k Y M U) (hU : ∀ u, (F u)ᵀ * F u = 1) (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (l : J → List (Name r)) (V : J → ℝ)
    (hV : ∀ j, 0 < V j) (hl : ∀ j, 0 < peak s (l j)) : Stir (ι ⊕ Σ i, Slot N (l i)) k Y M U J where
  B y m u := S.B y (fun i x => m i (.inl x)) u
  B_meas := by
    have a : Measurable fun m : Coef (ι ⊕ Σ i, Slot N (l i)) k => (fun i x => m i (.inl x) : Coef ι k) :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun x => (measurable_pi_apply _).comp (measurable_pi_apply i)
    exact S.B_meas.comp ((measurable_fst.fst.prodMk (a.comp measurable_fst.snd)).prodMk measurable_snd)
  a := S.a
  C := S.C
  C0 := S.C0
  grow y m u := by
    refine (S.grow y _ u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) S.C0))
    rw [mass1, mass1, Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  t := dirs F ι s l fun j => V j / peak s (l j)
  t_meas := dirs_meas hF l _
  D := ∑ j, √(V j)
  D0 := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  t_le j u m i := by
    refine (coef_sq_le _ m i).trans ?_
    rw [dirs_kern h0 hm l (fun j => (div_pos (hV j) (hl j)).le) j le_rfl, show overlap (F u) (F u) = 1 from hU u, mono_split]
    change √(V j / peak s (l j) * peak s (l j)) ≤ _
    rw [div_mul_cancel₀ _ (hl j).ne']
    exact Finset.single_le_sum (f := fun j => √(V j)) (fun _ _ => Real.sqrt_nonneg _) (Finset.mem_univ j)
  orth j j' h d u u' := dirs_orth l _ h d u u'
  V := V
  size j u := by
    rw [dirs_kern h0 hm l (fun j => (div_pos (hV j) (hl j)).le) j le_rfl, show overlap (F u) (F u) = 1 from hU u, mono_split]
    exact div_mul_cancel₀ _ (hl j).ne'
  calm j u d ε y m u' := by
    congr 1
    funext i x
    simp [dirs]
  r := S.r
  r_pos := S.r_pos
  rows y i z m u := S.rows y i z _ u
  L := S.L
  L_pos := S.L_pos
  root y m m' u h := by
    refine (S.root y _ _ u fun i hi => by rw [h i hi]).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) S.L_pos.le)
    rw [Fintype.sum_sum_type]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The perturbed system has the listed kernels. -/
def Core.framed (S : Core ι k Y M U) (hU : ∀ u, (F u)ᵀ * F u = 1) (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (l : J → List (Name r)) (V : J → ℝ)
    (hV : ∀ j, 0 < V j) (hl : ∀ j, 0 < peak s (l j)) : Framed (S.stir hF hU h0 hm l V hV hl) s r N where
  F := F
  F_meas := hF
  unit := hU
  l := l
  w j := V j / peak s (l j)
  w_pos j := div_pos (hV j) (hl j)
  kern j _ hd u u' := dirs_kern h0 hm l (fun j => (div_pos (hV j) (hl j)).le) j hd u u'

omit [DecidableEq J] in
/-- The total direction at the root. -/
theorem Stir.root_len (S : Stir ι k Y M U J) (x : J → ℝ) (u : U) : len (∑ j, x j • S.t j u 0) ≤ √(∑ j, x j ^ 2 * S.V j) := by
  refine Real.sqrt_le_sqrt ?_
  have a (t t' : Coef ι k) : meet 0 t t' = ∑ i, t 0 i * t' 0 i := by
    rw [meet, Finset.sum_eq_single 0]
    · simp
    · intro m _ hm; exact if_neg fun h => hm (Fin.ext (by simpa using h))
    · simp
  have e : ∑ i, (∑ j, x j • S.t j u 0) i ^ 2 = ∑ j, ∑ j', x j * x j' * meet 0 (S.t j u) (S.t j' u) := by
    have q (i : ι) : (∑ j, x j • S.t j u 0) i ^ 2 = ∑ j, ∑ j', (x j * S.t j u 0 i) * (x j' * S.t j' u 0 i) := by
      rw [← Finset.sum_mul_sum, sq, Finset.sum_apply]
      rfl
    simp only [a, q, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun i _ => by ring))
  rw [e]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by rw [S.orth j j' h.symm, mul_zero]) (by simp), sq]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (meet_sq_le 0 _ _ (S.size j u) (S.size j u))) (mul_self_nonneg _)
end Projection.Gibbs
#print axioms Projection.Gibbs.Core.stir
#print axioms Projection.Gibbs.Core.framed
#print axioms Projection.Gibbs.Stir.root_len
