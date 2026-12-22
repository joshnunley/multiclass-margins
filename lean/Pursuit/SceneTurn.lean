import Pursuit.PlainTurn
/-! **The tangent identity of an interpolating system.** The system of `Scene` is a sum over rows and one
linear term, and its directions are smooth in the frame. The covariances after a small rotation
are derivatives of explicit functions of the overlaps. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

section forms
variable {ι : Type} [Fintype ι] {k : ℕ}

/-- The covariance with a fixed direction, as a linear form. -/
def meetL (d : ℕ) (v : Coef ι k) : Coef ι k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => meet d t v
      map_add' := fun t u => by
        simp only [meet, Pi.add_apply, add_mul, Finset.sum_add_distrib, ← Finset.sum_filter]
      map_smul' := fun a t => by
        simp only [meet, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply, ← Finset.sum_filter] }

theorem meetL_apply (d : ℕ) (t v : Coef ι k) : meetL d v t = meet d t v := rfl

theorem meet_comm (d : ℕ) (t v : Coef ι k) : meet d t v = meet d v t :=
  Finset.sum_congr rfl fun l _ => by simp only [mul_comm]

theorem meet_add (d : ℕ) (t t' v : Coef ι k) : meet d (t + t') v = meet d t v + meet d t' v := map_add (meetL d v) t t'

theorem meet_sum {J : Type} (S : Finset J) (d : ℕ) (x : J → ℝ) (t : J → Coef ι k) (v : Coef ι k) : meet d (∑ j ∈ S, x j • t j) v = ∑ j ∈ S, x j * meet d (t j) v := by
  have := map_sum (meetL d v) (fun j => x j • t j) S
  simp only [map_smul, smul_eq_mul] at this
  exact this

/-- The covariance with the derivative of a direction. -/
theorem meet_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → Coef ι k} {W : F} (hf : DifferentiableAt ℝ f W) (d : ℕ) (v : Coef ι k) {g : F → ℝ} (hg : ∀ W, meet d (f W) v = g W)
    {g' : F →L[ℝ] ℝ} (h : HasFDerivAt g g' W) (X : F) : meet d (fderiv ℝ f W X) v = g' X := by
  have a : HasFDerivAt (fun t : Coef ι k => meetL d v t) (meetL d v) (f W) := (meetL d v).hasFDerivAt
  have b := a.comp W hf.hasFDerivAt
  have c : (fun W => meetL d v (f W)) = g := funext hg
  have e : HasFDerivAt g ((meetL d v).comp (fderiv ℝ f W)) W := by rw [← c]; exact b
  rw [← e.unique h]; rfl
end forms

namespace Plain
variable {ι : Type} [Fintype ι] {k M N : ℕ} {Y κ r : Type} [MeasurableSpace Y] [Fintype κ] [Fintype r] [DecidableEq r]

/-- Smooth directions, from continuously differentiable functions. -/
def Smooth.of (P : Plain ι k M Y (St N r) κ) {R : Fin M → κ → Matrix (Fin N) r ℝ → Coef ι k} (hR : ∀ i α, ContDiff ℝ 1 (R i α)) {Λ : Matrix (Fin N) r ℝ → Coef ι k} (hΛ : ContDiff ℝ 1 Λ)
    (R_eq : ∀ i α u, P.R i α u = R i α (fr u)) (Λ_eq : ∀ u, P.Λ u = Λ (fr u)) : P.Smooth where
  R := R
  dR i α := fderiv ℝ (R i α)
  R_der i α W := ((hR i α).differentiable one_ne_zero W).hasFDerivAt
  R_cont i α := (hR i α).continuous_fderiv one_ne_zero
  Λ := Λ
  dΛ := fderiv ℝ Λ
  Λ_der W := (hΛ.differentiable one_ne_zero W).hasFDerivAt
  Λ_cont := hΛ.continuous_fderiv one_ne_zero
  R_eq := R_eq
  Λ_eq := Λ_eq

theorem fr_norm (u : St N r) : ‖fr u‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self (fr u)
  rw [conjTranspose_eq_transpose_of_trivial, fr_unit] at h
  have o : ‖(1 : Mat r)‖ ≤ 1 := by
    have := overlap_norm (fr_unit u) (fr_unit u)
    rwa [overlap, fr_unit] at this
  nlinarith [norm_nonneg (fr u)]

/-- All directions of the rotation are bounded. -/
theorem Smooth.bounded {P : Plain ι k M Y (St N r) κ} (S : P.Smooth) {s : Fin k → ℝ} (c : Bush (gauss ι) k s) (e : Mat r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ i z z' l x, |S.dirs c e i z z' l x| ≤ B := by
  have pr : ProperSpace (Matrix (Fin N) r ℝ) := FiniteDimensional.proper ℝ _
  have ch : Continuous fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => horizontal q.1 q.2 := (continuous_const.sub (continuous_fst.matrix_mul continuous_fst.matrix_transpose)).matrix_mul continuous_snd
  have one {f : Matrix (Fin N) r ℝ → Matrix (Fin N) r ℝ →L[ℝ] Coef ι k} (hf : Continuous f) :
      ∃ B : ℝ, ∀ (u u' : St N r) l x, |f (fr u) (horizontal (fr u) (fr u' * e)) l x| ≤ B := by
    have a : Continuous fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => f q.1 (horizontal q.1 q.2) := (hf.comp continuous_fst).clm_apply ch
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : Matrix (Fin N) r ℝ) 1).prod (isCompact_closedBall (0 : Matrix (Fin N) r ℝ) ‖e‖)).exists_bound_of_continuousOn a.continuousOn
    refine ⟨B, fun u u' l x => ?_⟩
    have h := hB (fr u, fr u' * e) ⟨by simpa using fr_norm u, by
      rw [mem_closedBall_zero_iff]
      exact (l2_opNorm_mul _ _).trans ((mul_le_mul_of_nonneg_right (fr_norm u') (norm_nonneg _)).trans (one_mul _).le)⟩
    have a1 := norm_le_pi_norm (f (fr u) (horizontal (fr u) (fr u' * e))) l
    have a2 := norm_le_pi_norm (f (fr u) (horizontal (fr u) (fr u' * e)) l) x
    exact (a2.trans a1).trans h
  have all (i : Option (Fin M × κ)) : ∃ B : ℝ, ∀ z z' l x, |S.dirs c e i z z' l x| ≤ B := by
    rcases i with _ | i
    · obtain ⟨B, hB⟩ := one S.Λ_cont
      exact ⟨B, fun z z' => hB z.2 z'.2⟩
    · obtain ⟨B, hB⟩ := one (S.R_cont i.1 i.2)
      exact ⟨B, fun z z' => hB z.2 z'.2⟩
  choose B hB using all
  refine ⟨∑ i, |B i|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun i z z' l x => ?_⟩
  exact (hB i z z' l x).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
end Plain

/-- The overlap of a frame with the small rotation of another one. -/
def veer {N : ℕ} {r : Type} [Fintype r] (e : Mat r) (U V W : Matrix (Fin N) r ℝ) : Mat r := eᵀ * (Vᵀ * W - (Vᵀ * U) * (Uᵀ * W))

theorem veer_eq {N : ℕ} {r : Type} [Fintype r] (e : Mat r) (U V W : Matrix (Fin N) r ℝ) : (horizontal U (V * e))ᵀ * W = veer e U V W := by
  rw [horizontal, veer, transpose_mul, transpose_mul, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]

theorem veer_self {N : ℕ} {r : Type} [Fintype r] [DecidableEq r] (e : Mat r) {U : Matrix (Fin N) r ℝ} (hU : Uᵀ * U = 1) (V : Matrix (Fin N) r ℝ) : veer e U V U = 0 := by
  rw [veer, hU, Matrix.mul_one, sub_self, Matrix.mul_zero]

theorem veer_norm {N : ℕ} {r : Type} [Fintype r] [DecidableEq r] (e : Mat r) (u v w : St N r) : ‖veer e (fr u) (fr v) (fr w)‖ ≤ 2 * ‖e‖ := by
  have o (a b : St N r) : ‖(fr a)ᵀ * fr b‖ ≤ 1 := overlap_norm (fr_unit a) (fr_unit b)
  have t : ‖eᵀ‖ = ‖e‖ := by rw [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have m : ‖(fr v)ᵀ * fr u * ((fr u)ᵀ * fr w)‖ ≤ 1 := (norm_mul_le _ _).trans (mul_le_one₀ (o _ _) (norm_nonneg _) (o _ _))
  refine (norm_mul_le _ _).trans ?_
  rw [t, mul_comm]
  refine mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
  linarith [o v w]

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The direction of an input, for any matrix. -/
def ray1 (i : Fin M) (α : r) (W : Matrix (Fin N) r ℝ) : Coef S.Marks k := wide (Rig.Slots N S.l) (S.P.row X M S.θ W i α)

/-- The weight of a perturbation. -/
def bulk (j : J) : ℝ := S.V j / peak s (S.l j)

theorem bulk_pos (j : J) : 0 < S.bulk j := div_pos (S.hV j) (S.hl j)

/-- The direction of a perturbation, for any matrix. -/
def ray2 (j : J) (W : Matrix (Fin N) r ℝ) : Coef S.Marks k := fun m => Sum.elim (fun _ => 0) fun p => if p.1 = j then √(S.bulk j * step s (trees (S.l j)) m) * ray (S.l p.1) W p.2 else 0

/-- The direction of the linear term, for any matrix. -/
def ray3 (W : Matrix (Fin N) r ℝ) : Coef S.Marks k := wide (Rig.Slots N S.l) (S.P.fld X M S.θ W) + ∑ j, S.x j • S.ray2 j W

theorem ray1_smooth (i : Fin M) (α : r) : ContDiff ℝ 1 (S.ray1 i α) := by
  refine contDiff_pi.mpr fun m => contDiff_pi.mpr fun z => ?_
  rcases z with (z | z | z) | z
  · simp only [ray1, wide, Rig.row, Sum.elim_inl]
    split_ifs
    · exact contDiff_const.mul (entry_smooth _ _)
    · exact contDiff_const
    · exact contDiff_const
  all_goals exact contDiff_const

theorem ray2_smooth (j : J) : ContDiff ℝ 1 (S.ray2 j) := by
  refine contDiff_pi.mpr fun m => contDiff_pi.mpr fun z => ?_
  rcases z with z | z
  · exact contDiff_const
  · simp only [ray2, Sum.elim_inr]
    split_ifs
    · exact contDiff_const.mul (contDiff_pi.mp (ray_smooth (S.l z.1)) z.2)
    · exact contDiff_const

theorem ray3_smooth : ContDiff ℝ 1 S.ray3 := by
  refine ContDiff.add (contDiff_pi.mpr fun m => contDiff_pi.mpr fun z => ?_) (ContDiff.sum fun j _ => (S.ray2_smooth j).const_smul (S.x j))
  rcases z with (z | z | z | z) | z
  · exact contDiff_const
  · exact contDiff_const
  · simp only [wide, Rig.fld, Sum.elim_inl, Sum.elim_inr, mul_apply]
    exact contDiff_const.mul (contDiff_const.mul (ContDiff.sum fun a _ => (entry_smooth _ _).mul contDiff_const))
  · exact contDiff_const
  · exact contDiff_const

theorem cov1 (i i' : Fin M) (α β : r) (W V : Matrix (Fin N) r ℝ) (d : ℕ) :
    meet d (S.ray1 i α W) (S.ray1 i' β V) = if i = i' then Real.sin S.θ ^ 2 * (Wᵀ * V) α β + Real.cos S.θ ^ 2 * trail S.P.B d α β else 0 := by
  rw [ray1, ray1, wide_meet]
  split_ifs with h
  · subst h; exact S.P.row_meet S.θ W V i α β d
  · exact S.P.row_other S.θ W V h α β d

theorem wide_ray2 (t : Coef (Site M N r X) k) (j : J) (V : Matrix (Fin N) r ℝ) (d : ℕ) : meet d (wide (Rig.Slots N S.l) t) (S.ray2 j V) = 0 := by
  refine Finset.sum_eq_zero fun m _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun z _ => ?_
    rcases z with z | z
    · simp only [ray2, Sum.elim_inl, mul_zero]
    · simp only [wide, Sum.elim_inr, zero_mul]
  · rfl

theorem cov13 (i : Fin M) (α : r) (W V : Matrix (Fin N) r ℝ) (d : ℕ) : meet d (S.ray3 V) (S.ray1 i α W) = 0 := by
  rw [ray3, meet_add, meet_sum, ray1, wide_meet, meet_comm, S.P.row_fld, zero_add]
  exact Finset.sum_eq_zero fun j _ => by rw [meet_comm, S.wide_ray2, mul_zero]

theorem ray2_eq [MeasurableSpace (Matrix (Fin N) r ℝ)] (j : J) (W : Matrix (Fin N) r ℝ) : S.ray2 j W = dirs (fun W : Matrix (Fin N) r ℝ => W) (Site M N r X) s S.l S.bulk j W := rfl

theorem cov2 (j j' : J) (W V : Matrix (Fin N) r ℝ) {d : ℕ} (hd : d ≤ k) :
    meet d (S.ray2 j W) (S.ray2 j' V) = if j = j' then S.bulk j * (code s d ^ trees (S.l j) * spins (S.l j) (Wᵀ * V)) else 0 := by
  let _ : MeasurableSpace (Matrix (Fin N) r ℝ) := ⊤
  rw [S.ray2_eq, S.ray2_eq]
  split_ifs with h
  · subst h
    rw [dirs_kern S.h0 S.hm S.l (fun j => (S.bulk_pos j).le) j hd, mono_split]; rfl
  · exact dirs_orth S.l S.bulk h d W V

/-- The covariance of the linear term as a function of the overlap. -/
def well (d : ℕ) (R : Mat r) : ℝ := Real.cos S.θ ^ 2 * (N * (trail S.P.A d * R).trace) + ∑ j, S.x j ^ 2 * (S.bulk j * (code s d ^ trees (S.l j) * spins (S.l j) R))

theorem cov3 (W V : Matrix (Fin N) r ℝ) {d : ℕ} (hd : d ≤ k) : meet d (S.ray3 W) (S.ray3 V) = S.well d (Wᵀ * V) := by
  have a : meet d (wide (Rig.Slots N S.l) (S.P.fld X M S.θ W)) (S.ray3 V) = Real.cos S.θ ^ 2 * (N * (trail S.P.A d * (Wᵀ * V)).trace) := by
    rw [meet_comm, ray3, meet_add, meet_sum, wide_meet, meet_comm, S.P.fld_meet, Finset.sum_eq_zero, add_zero]
    exact fun j _ => by rw [meet_comm, S.wide_ray2, mul_zero]
  have b (j : J) : meet d (S.ray2 j W) (S.ray3 V) = S.x j * (S.bulk j * (code s d ^ trees (S.l j) * spins (S.l j) (Wᵀ * V))) := by
    rw [meet_comm, ray3, meet_add, meet_sum, S.wide_ray2, zero_add, Finset.sum_eq_single j]
    · rw [meet_comm, S.cov2 j j W V hd, if_pos rfl]
    · intro j' _ h
      rw [meet_comm, S.cov2 j j' W V hd, if_neg h.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ j) h
  rw [ray3, meet_add, a, meet_sum, well]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by rw [b]; ring

/-- The size of the linear term. -/
def girth : ℝ := S.well k 1

/-- **The system with the rows in `E`, as a sum over rows and one linear term.** -/
def plain (E : Finset (Fin M)) : Plain S.Marks k M Y (St N r) r where
  h := S.h
  E := E
  R i α u := S.ray1 i α (fr u)
  R_meas i α := by
    let _ : MeasurableSpace (Matrix (Fin N) r ℝ) := borel _
    have : BorelSpace (Matrix (Fin N) r ℝ) := ⟨rfl⟩
    exact (S.ray1_smooth i α).continuous.measurable.comp fr_all
  Λ u := S.ray3 (fr u)
  Λ_meas := by
    let _ : MeasurableSpace (Matrix (Fin N) r ℝ) := borel _
    have : BorelSpace (Matrix (Fin N) r ℝ) := ⟨rfl⟩
    exact S.ray3_smooth.continuous.measurable.comp fr_all
  D := 1 + √S.girth
  D0 := add_nonneg zero_le_one (Real.sqrt_nonneg _)
  R_le i α u l x := by
    refine (coef_sq_le _ l x).trans ?_
    rw [ray1, wide_meet, S.P.row_diag, one_apply_eq, Real.sqrt_one]
    exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  Λ_le u l x := by
    refine (coef_sq_le _ l x).trans ?_
    rw [S.cov3 _ _ le_rfl, fr_unit]
    exact le_add_of_nonneg_left zero_le_one

theorem plain_en (E : Finset (Fin M)) (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (u : St N r) : (S.plain E).H z u = (S.sys E).H S.x z u := by
  have a (m : Coef S.Marks k) : pair (S.ray3 (fr u)) m = pair (S.P.fld X M S.θ (fr u)) (fun l z => m l (.inl z)) + ∑ j, S.x j * pair ((S.sys E).t j u) m := by
    have q := map_add (pairL m) (wide (Rig.Slots N S.l) (S.P.fld X M S.θ (fr u))) (∑ j, S.x j • S.ray2 j (fr u))
    rw [map_sum] at q
    simp only [map_smul, smul_eq_mul, pairL_apply, wide_pair] at q
    exact q
  change ∑ i ∈ E, S.h.f (z.1.1 i) (fun α => pair (S.ray1 i α (fr u)) (Fin.cons z.1.2 z.2)) + pair (S.ray3 (fr u)) (Fin.cons z.1.2 z.2) = _
  rw [a, ← add_assoc]
  simp only [ray1, wide_pair]
  rfl

theorem plain_av (E : Finset (Fin M)) (n : ℕ) (Φ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ) :
    (S.plain E).av S.c (Measure.pi fun _ : Fin M => S.ν) S.ρ n Φ = S.av E n Φ := by
  have : (S.plain E).H = (S.sys E).H S.x := funext fun z => funext fun u => S.plain_en E z u
  rw [Plain.av, this]; rfl

/-- The directions are smooth. -/
def smooth (E : Finset (Fin M)) : (S.plain E).Smooth := Plain.Smooth.of (S.plain E) S.ray1_smooth S.ray3_smooth (fun _ _ _ => rfl) fun _ => rfl

/-- The overlap as a linear function of the first matrix. -/
def lap (V : Matrix (Fin N) r ℝ) : Matrix (Fin N) r ℝ →L[ℝ] Mat r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun W => Wᵀ * V
      map_add' := fun W W' => by rw [transpose_add, Matrix.add_mul]
      map_smul' := fun a W => by rw [transpose_smul, Matrix.smul_mul]; rfl }

theorem slide1 (i i' : Fin M) (α β : r) (W V Z : Matrix (Fin N) r ℝ) (d : ℕ) :
    meet d (fderiv ℝ (S.ray1 i α) W Z) (S.ray1 i' β V) = if i = i' then Real.sin S.θ ^ 2 * (Zᵀ * V) α β else 0 := by
  have hf := (S.ray1_smooth i α).differentiable one_ne_zero W
  by_cases h : i = i'
  · subst h
    let L : Matrix (Fin N) r ℝ →L[ℝ] ℝ := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℝ α β)).comp (lap V)
    have hL : HasFDerivAt (fun W : Matrix (Fin N) r ℝ => Real.sin S.θ ^ 2 * (Wᵀ * V) α β + Real.cos S.θ ^ 2 * trail S.P.B d α β) (Real.sin S.θ ^ 2 • L) W := by
      have := (L.hasFDerivAt (x := W)).const_mul (Real.sin S.θ ^ 2)
      exact this.add_const _
    rw [meet_deriv hf d (S.ray1 i β V) (fun W => by rw [S.cov1, if_pos rfl]) hL Z, if_pos rfl]; rfl
  · rw [meet_deriv hf d (S.ray1 i' β V) (g := fun _ => 0) (fun W => by rw [S.cov1, if_neg h]) (hasFDerivAt_const _ _) Z, if_neg h]; rfl

theorem slide13 (i : Fin M) (α : r) (W V Z : Matrix (Fin N) r ℝ) (d : ℕ) : meet d (fderiv ℝ (S.ray1 i α) W Z) (S.ray3 V) = 0 := by
  rw [meet_deriv ((S.ray1_smooth i α).differentiable one_ne_zero W) d (S.ray3 V) (g := fun _ => 0) (fun W => by rw [meet_comm, S.cov13]) (hasFDerivAt_const _ _) Z]; rfl

theorem slide31 (i : Fin M) (α : r) (W V Z : Matrix (Fin N) r ℝ) (d : ℕ) : meet d (fderiv ℝ S.ray3 W Z) (S.ray1 i α V) = 0 := by
  rw [meet_deriv (S.ray3_smooth.differentiable one_ne_zero W) d (S.ray1 i α V) (g := fun _ => 0) (fun W => by rw [S.cov13]) (hasFDerivAt_const _ _) Z]; rfl

/-- The derivative of the covariance of the perturbations. -/
def ripple (d : ℕ) (R T : Mat r) : ℝ := ∑ j, S.x j ^ 2 * (S.bulk j * (code s d ^ trees (S.l j) * fderiv ℝ (spins (S.l j)) R T))

theorem slide3 (W V Z : Matrix (Fin N) r ℝ) {d : ℕ} (hd : d ≤ k) :
    meet d (fderiv ℝ S.ray3 W Z) (S.ray3 V) = Real.cos S.θ ^ 2 * (N * (trail S.P.A d * (Zᵀ * V)).trace) + S.ripple d (Wᵀ * V) (Zᵀ * V) := by
  let T : Mat r →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((Matrix.traceLinearMap r ℝ ℝ).comp (LinearMap.mulLeft ℝ (trail S.P.A d)))
  have h1 : HasFDerivAt (fun W : Matrix (Fin N) r ℝ => Real.cos S.θ ^ 2 * (N * (trail S.P.A d * (Wᵀ * V)).trace)) (Real.cos S.θ ^ 2 • ((N:ℝ) • T.comp (lap V))) W :=
    (((T.comp (lap V)).hasFDerivAt (x := W)).const_mul (N:ℝ)).const_mul _
  have h2 (j : J) : HasFDerivAt (fun W : Matrix (Fin N) r ℝ => S.x j ^ 2 * (S.bulk j * (code s d ^ trees (S.l j) * spins (S.l j) (Wᵀ * V))))
      (S.x j ^ 2 • (S.bulk j • ((code s d ^ trees (S.l j)) • (fderiv ℝ (spins (S.l j)) (Wᵀ * V)).comp (lap V)))) W := by
    have a : HasFDerivAt (spins (S.l j)) (fderiv ℝ (spins (S.l j)) (Wᵀ * V)) (lap V W) := ((spins_smooth (S.l j)).differentiable one_ne_zero _).hasFDerivAt
    have b := a.comp W (lap V).hasFDerivAt
    exact ((b.const_mul _).const_mul _).const_mul _
  have h3 := h1.add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => h2 j)
  rw [meet_deriv (S.ray3_smooth.differentiable one_ne_zero W) d (S.ray3 V) (fun W => S.cov3 W V hd) h3 Z]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul, ripple]
  rfl
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.plain_av
#print axioms Projection.Gibbs.Scene.slide1
#print axioms Projection.Gibbs.Scene.slide3
#print axioms Projection.Gibbs.Plain.Smooth.bounded
