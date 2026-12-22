import Label
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-! The permutations of the classes act on the simplex by reflections. A second moment that is
invariant under all of them is a multiple of the identity. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The reflection that exchanges two vertices. -/
def flip (i j : Fin (r + 1)) : Ev r ≃ₗᵢ[ℝ] Ev r := (ℝ ∙ (Δ.v i - Δ.v j))ᗮ.reflection

theorem flip_flip (i j : Fin (r + 1)) (x : Ev r) : flip Δ i j (flip Δ i j x) = x := Submodule.reflection_reflection _ x

theorem flip_v (i j k : Fin (r + 1)) : flip Δ i j (Δ.v k) = Δ.v (Equiv.swap i j k) := by
  have h1 : flip Δ i j (Δ.v i) = Δ.v j := by
    refine Submodule.reflection_sub ?_
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Δ.vertex_sq, Δ.vertex_sq]
  by_cases hi : k = i
  · rw [hi, h1, Equiv.swap_apply_left]
  by_cases hj : k = j
  · rw [hj, Equiv.swap_apply_right, ← h1, flip_flip]
  rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, Δ.gram, Δ.gram, if_neg (Ne.symm hi), if_neg (Ne.symm hj), sub_self]

theorem flip_inner (i j : Fin (r + 1)) (x y : Ev r) : ⟪flip Δ i j x, y⟫ = ⟪x, flip Δ i j y⟫ := by
  rw [← (flip Δ i j).inner_map_map x, flip_flip]

theorem flip_cone (i j l : Fin (r + 1)) {t : ℝ} {y : Ev r} (hy : y ∈ Δ.cone l t) : flip Δ i j y ∈ Δ.cone (Equiv.swap i j l) t := by
  intro m hm
  have h1 : Equiv.swap i j m ≠ l := fun h => hm (by rw [← h, Equiv.swap_apply_self])
  have h2 := hy _ h1
  have h3 : Δ.dir (Equiv.swap i j l) m = flip Δ i j (Δ.dir l (Equiv.swap i j m)) := by
    rw [Simplex.dir, Simplex.dir, map_sub, flip_v, flip_v, Equiv.swap_apply_self]
  rw [h3, (flip Δ i j).inner_map_map]; exact h2

/-- A family of maps that respects the permutations of the classes. -/
def Even (f : Fin (r + 1) → Ev r → Ev r) : Prop := ∀ i j l z, f (Equiv.swap i j l) (flip Δ i j z) = flip Δ i j (f l z)

theorem push_even (t : ℝ) : Even Δ (Δ.push t) := by
  intro i j l z
  have h1 := Δ.push_least (flip_cone Δ i j l (Δ.near_mem (t := t) (l := l) z)) (flip Δ i j z)
  have h2 := flip_cone Δ i j _ (Δ.near_mem (t := t) (l := Equiv.swap i j l) (flip Δ i j z))
  rw [Equiv.swap_apply_self] at h2
  have h3 := Δ.push_least h2 z
  have e1 : ‖flip Δ i j (Δ.near t l z) - flip Δ i j z‖ = ‖Δ.push t l z‖ := by
    rw [← map_sub, (flip Δ i j).norm_map, Simplex.near]; congr 1; abel
  have e2 : ‖flip Δ i j (Δ.near t (Equiv.swap i j l) (flip Δ i j z)) - z‖ = ‖Δ.push t (Equiv.swap i j l) (flip Δ i j z)‖ := by
    have e3 : flip Δ i j (Δ.near t (Equiv.swap i j l) (flip Δ i j z)) - z =
        flip Δ i j (Δ.near t (Equiv.swap i j l) (flip Δ i j z) - flip Δ i j z) := by rw [map_sub, flip_flip]
    rw [e3, (flip Δ i j).norm_map, Simplex.near]; congr 1; abel
  rw [e1] at h1; rw [e2] at h3
  have h4 : ‖flip Δ i j (Δ.near t l z) - Δ.near t (Equiv.swap i j l) (flip Δ i j z)‖ = 0 := by
    have := sq_nonneg ‖Δ.near t (Equiv.swap i j l) (flip Δ i j z)‖
    have h5 := sq_nonneg ‖flip Δ i j (Δ.near t (Equiv.swap i j l) (flip Δ i j z)) - Δ.near t l z‖
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _))
  have h5 := sub_eq_zero.mp (norm_eq_zero.mp h4)
  rw [Simplex.near, Simplex.near, map_add] at h5
  exact (add_left_cancel h5).symm

/-- The first `r` vertices after the zeroth form a basis. -/
theorem vertex_indep : LinearIndependent ℝ fun i : Fin r => Δ.v i.succ := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h (j : Fin r) : c j = (∑ i, c i) / ((r:ℝ) + 1) := by
    have h1 := congrArg (fun x => ⟪x, Δ.v j.succ⟫) hc
    simp only [sum_inner, real_inner_smul_left, Δ.gram, inner_zero_left, mul_sub, Finset.sum_sub_distrib, Fin.succ_inj, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.sum_mul] at h1
    rw [div_eq_mul_one_div]; linarith
  have hs : ∑ i, c i = 0 := by
    have h1 : ∑ i, c i = ∑ _i : Fin r, (∑ i, c i) / ((r:ℝ) + 1) := Finset.sum_congr rfl fun j _ => h j
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have h2 : (0:ℝ) < (r:ℝ) + 1 := by positivity
    field_simp at h1; linarith
  intro j; rw [h j, hs, zero_div]

theorem vertex_sum : ∑ i, Δ.v i = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum, Δ.gram, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; field_simp; ring

/-- **A symmetric form that is invariant under the permutations of the classes is scalar.** -/
theorem scalar (hr : 0 < r) {T : Mt r} (h : ∀ i j x y, ⟪flip Δ i j x, act T (flip Δ i j y)⟫ = ⟪x, act T y⟫) : T = (T.trace / r) • 1 := by
  let f (i j : Fin (r + 1)) := ⟪Δ.v i, act T (Δ.v j)⟫
  have hf (a b i j : Fin (r + 1)) : f (Equiv.swap a b i) (Equiv.swap a b j) = f i j := by
    show ⟪Δ.v _, act T (Δ.v _)⟫ = _
    rw [← flip_v, ← flip_v]; exact h _ _ _ _
  have h1 (i) : f i i = f 0 0 := by have := hf i 0 i i; rw [Equiv.swap_apply_left] at this; exact this.symm
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have h2 {i j : Fin (r + 1)} (hij : i ≠ j) : f i j = -(f 0 0 / r) := by
    have a1 (k) (hk : k ≠ j) : f k j = f i j := by
      have := hf i k i j
      rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hij.symm hk.symm] at this
      exact this
    have a2 : ∑ k, f k j = 0 := by simp only [f]; rw [← sum_inner, vertex_sum, inner_zero_left]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Finset.sum_congr rfl fun k hk => a1 k (Finset.ne_of_mem_erase hk), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, h1] at a2
    field_simp; linarith
  set α := f 0 0 * ((r:ℝ) + 1) / r with hα
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank (vertex_indep Δ) (by simp)
  have hb (i) : b i = Δ.v i.succ := by simp [b]
  have h3 : act T = act (α • (1 : Mt r)) := by
    refine ContinuousLinearMap.coe_injective (b.ext fun j => ?_)
    have key {w : Ev r} (hw : ∀ i, ⟪b i, w⟫ = 0) : w = 0 := by
      refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
      nth_rw 1 [← b.sum_repr w]
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => by rw [real_inner_smul_left, hw, mul_zero]
    refine sub_eq_zero.mp (key fun i => ?_)
    rw [inner_sub_right, sub_eq_zero]
    rw [hb, hb]
    show f i.succ j.succ = ⟪Δ.v i.succ, act (α • (1 : Mt r)) (Δ.v j.succ)⟫
    rw [act_smul, real_inner_smul_right]
    have h4 : act (1 : Mt r) (Δ.v j.succ) = Δ.v j.succ := by simp [act]
    rw [h4, Δ.gram]
    by_cases hij : i.succ = j.succ
    · rw [hij, h1, if_pos rfl, hα]; field_simp; ring
    · rw [h2 hij, if_neg hij, hα]; field_simp; ring
  have h4 : T = α • 1 := (toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).injective h3
  have h5 : T.trace = α * r := by rw [h4, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [h5, mul_div_cancel_right₀ _ hr'.ne']; exact h4

theorem inner_act' (M : Mt r) (x y : Ev r) : ⟪x, act M y⟫ = ∑ i, ∑ j, x i * y j * M i j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : act M y i = ∑ j, M i j * y j := rfl
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem second_form {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X : A → Ev r} (hX : MemLp X 2 ν) (x y : Ev r) :
    ⟪x, act (second ν X) y⟫ = ∫ a, ⟪x, X a⟫ * ⟪y, X a⟫ ∂ν := by
  have hi (i j : Fin r) : Integrable (fun a => (x i * y j) * (X a i * X a j)) ν :=
    ((coord_memLp hX i).integrable_mul (coord_memLp hX j)).const_mul _
  have e (a : A) : ⟪x, X a⟫ * ⟪y, X a⟫ = ∑ i, ∑ j, (x i * y j) * (X a i * X a j) := by
    rw [PiLp.inner_apply, PiLp.inner_apply, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j, inner_act']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; simp only [second, Matrix.of_apply]

/-- **Second moments of a symmetric family are scalar.** -/
theorem family_scalar (hr : 0 < r) {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X : Fin (r + 1) → A → Ev r} (hX : ∀ l, MemLp (X l) 2 ν)
    {τ : Fin (r + 1) → Fin (r + 1) → A → A} (hτ : ∀ i j, MeasurePreserving (τ i j) ν ν)
    (h : ∀ i j l a, X (Equiv.swap i j l) (τ i j a) = flip Δ i j (X l a)) (M : Mt r) :
    ∑ l, (M * second ν (X l)).trace = M.trace * ((∑ l, ∫ a, ‖X l a‖ ^ 2 ∂ν) / r) := by
  set T : Mt r := ∑ l, second ν (X l) with hT
  have h1 (x y : Ev r) : ⟪x, act T y⟫ = ∑ l, ∫ a, ⟪x, X l a⟫ * ⟪y, X l a⟫ ∂ν := by
    have : act T y = ∑ l, act (second ν (X l)) y := by rw [hT, act, map_sum]; simp [act]
    rw [this, inner_sum]
    exact Finset.sum_congr rfl fun l _ => second_form (hX l) x y
  have h2 : T = (T.trace / r) • 1 := by
    refine scalar Δ hr fun i j x y => ?_
    rw [h1, h1, ← Equiv.sum_comp (Equiv.swap i j)]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : AEStronglyMeasurable (fun a => ⟪flip Δ i j x, X (Equiv.swap i j l) a⟫ * ⟪flip Δ i j y, X (Equiv.swap i j l) a⟫) (ν.map (τ i j)) := by
      rw [(hτ i j).map_eq]
      exact ((hX _).aestronglyMeasurable.const_inner).mul ((hX _).aestronglyMeasurable.const_inner)
    conv_lhs => rw [← (hτ i j).map_eq]
    rw [integral_map (hτ i j).measurable.aemeasurable hm]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [h, (flip Δ i j).inner_map_map]
  have h3 : T.trace = ∑ l, ∫ a, ‖X l a‖ ^ 2 ∂ν := by
    rw [hT, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := trace_second (hX l) 1
    rw [Matrix.one_mul] at this; rw [this]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [act, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, ← hT]
  conv_lhs => rw [h2]
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, h3, mul_comm]

/-- Permutations of the classes keep the Gaussian law. -/
theorem flip_law (i j : Fin (r + 1)) : MeasurePreserving (flip Δ i j) (stdGaussian (Ev r)) (stdGaussian (Ev r)) :=
  ⟨(flip Δ i j).continuous.measurable, stdGaussian_map _⟩
end Multi
#print axioms Multi.family_scalar
#print axioms Multi.push_even
#print axioms Multi.flip_law
