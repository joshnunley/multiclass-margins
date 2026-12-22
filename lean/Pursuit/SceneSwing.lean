import Pursuit.SwingRise
import Pursuit.SceneNear
/-! **The change of the pressure along the interpolation of Section 3.** All rows and the linear field
are exchanged at once. The terms at one state cancel, and the terms at two states are written with the
overlaps of the frames and the two paths. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

instance {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A] [MeasurableSingletonClass B] : MeasurableSingletonClass (A ⊕ B) := ⟨fun x => by
  rcases x with a | b
  · rw [← Set.image_singleton]; exact (measurableSet_singleton a).inl_image
  · rw [← Set.image_singleton]; exact (measurableSet_singleton b).inr_image⟩

theorem meet_zero {ι : Type} [Fintype ι] {k : ℕ} (d : ℕ) {t u : Coef ι k} (h : ∀ l x, t l x * u l x = 0) : meet d t u = 0 :=
  Finset.sum_eq_zero fun l _ => by
    split_ifs
    · exact Finset.sum_eq_zero fun x _ => h l x
    · rfl

/-- The potential of all rows, with one more input that enters linearly. -/
def rowsum {Y : Type} [MeasurableSpace Y] {r : Type} [Fintype r] {M : ℕ} (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (x : (Fin M × r) ⊕ Unit → ℝ) : ℝ :=
  ∑ i ∈ E, h.f (y i) (fun α => x (.inl (i, α))) + x (.inr ())

/-- Its first derivatives. -/
def rowsum1 {Y : Type} [MeasurableSpace Y] {r : Type} [Fintype r] {M : ℕ} (h : Pot Y r) (E : Finset (Fin M)) : (Fin M × r) ⊕ Unit → (Fin M → Y) → ((Fin M × r) ⊕ Unit → ℝ) → ℝ
  | .inl p, y, x => if p.1 ∈ E then h.f1 p.2 (y p.1) (fun α => x (.inl (p.1, α))) else 0
  | .inr _, _, _ => 1

/-- Its second derivatives. -/
def rowsum2 {Y : Type} [MeasurableSpace Y] {r : Type} [Fintype r] {M : ℕ} (h : Pot Y r) (E : Finset (Fin M)) : (Fin M × r) ⊕ Unit → (Fin M × r) ⊕ Unit → (Fin M → Y) → ((Fin M × r) ⊕ Unit → ℝ) → ℝ
  | .inl p, .inl q, y, x => if p.1 ∈ E ∧ q.1 = p.1 then h.f2 p.2 q.2 (y p.1) (fun α => x (.inl (p.1, α))) else 0
  | _, _, _, _ => 0

section rowsum
variable {Y : Type} [MeasurableSpace Y] {r : Type} [Fintype r] {M : ℕ} (h : Pot Y r) (E : Finset (Fin M))

/-- The inputs of one row. -/
def pickL (i : Fin M) : ((Fin M × r) ⊕ Unit → ℝ) →L[ℝ] (r → ℝ) := ContinuousLinearMap.pi fun α => ContinuousLinearMap.proj (.inl (i, α))

theorem pick_all (i : Fin M) : Measurable fun q : (Fin M → Y) × ((Fin M × r) ⊕ Unit → ℝ) => (q.1 i, fun α => q.2 (.inl (i, α))) :=
  ((measurable_pi_apply i).comp measurable_fst).prodMk (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)

theorem rowsum_meas : Measurable (Function.uncurry (rowsum h E)) :=
  (Finset.measurable_fun_sum _ fun i _ => h.f_meas.comp (pick_all i)).add ((measurable_pi_apply _).comp measurable_snd)

theorem rowsum1_meas (α : (Fin M × r) ⊕ Unit) : Measurable (Function.uncurry (rowsum1 h E α)) := by
  rcases α with p | p
  · by_cases hp : p.1 ∈ E
    · have a := (h.f1_meas p.2).comp (pick_all (r := r) (Y := Y) p.1)
      have e : Function.uncurry (rowsum1 h E (.inl p)) = Function.uncurry (h.f1 p.2) ∘ fun q : (Fin M → Y) × ((Fin M × r) ⊕ Unit → ℝ) => (q.1 p.1, fun α => q.2 (.inl (p.1, α))) := by
        funext q; simp [Function.uncurry, rowsum1, hp]
      rw [e]; exact a
    · have e : Function.uncurry (rowsum1 h E (.inl p)) = fun _ => 0 := by funext q; simp [Function.uncurry, rowsum1, hp]
      rw [e]; exact measurable_const
  · exact measurable_const

theorem rowsum2_meas (α β : (Fin M × r) ⊕ Unit) : Measurable (Function.uncurry (rowsum2 h E α β)) := by
  rcases α with p | p <;> rcases β with q | q
  · by_cases hp : p.1 ∈ E ∧ q.1 = p.1
    · have a := (h.f2_meas p.2 q.2).comp (pick_all (r := r) (Y := Y) p.1)
      have e : Function.uncurry (rowsum2 h E (.inl p) (.inl q)) = Function.uncurry (h.f2 p.2 q.2) ∘ fun q : (Fin M → Y) × ((Fin M × r) ⊕ Unit → ℝ) => (q.1 p.1, fun α => q.2 (.inl (p.1, α))) := by
        funext q; simp [Function.uncurry, rowsum2, hp]
      rw [e]; exact a
    · have e : Function.uncurry (rowsum2 h E (.inl p) (.inl q)) = fun _ => 0 := by funext x; simp only [Function.uncurry, rowsum2, if_neg hp]
      rw [e]; exact measurable_const
  all_goals exact measurable_const

theorem rowsum_der (y : Fin M → Y) (x : (Fin M × r) ⊕ Unit → ℝ) : HasFDerivAt (rowsum h E y) (∑ α, rowsum1 h E α y x • (ContinuousLinearMap.proj α : ((Fin M × r) ⊕ Unit → ℝ) →L[ℝ] ℝ)) x := by
  have a (i : Fin M) : HasFDerivAt (fun x : (Fin M × r) ⊕ Unit → ℝ => h.f (y i) (fun α => x (.inl (i, α))))
      ((∑ α, h.f1 α (y i) (fun α => x (.inl (i, α))) • (ContinuousLinearMap.proj α : (r → ℝ) →L[ℝ] ℝ)).comp (pickL i)) x := by
    have := (h.der1 (y i) (pickL i x)).comp x (pickL i).hasFDerivAt
    exact this
  have b := (HasFDerivAt.fun_sum (u := E) fun i _ => a i).add (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : (Fin M × r) ⊕ Unit => ℝ) (.inr ())).hasFDerivAt
  refine b.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Fintype.sum_sum_type, rowsum1, Fintype.sum_prod_type,
    ite_mul, zero_mul, Finset.univ_unique, Finset.sum_singleton, one_mul]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ E)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬i ∈ E) fun i hi => Finset.sum_eq_zero fun α _ => if_neg (Finset.mem_filter.mp hi).2, add_zero, Finset.filter_univ_mem]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun α _ => by rw [if_pos hi]; rfl

theorem rowsum_der2 (α : (Fin M × r) ⊕ Unit) (y : Fin M → Y) (x : (Fin M × r) ⊕ Unit → ℝ) :
    HasFDerivAt (rowsum1 h E α y) (∑ β, rowsum2 h E α β y x • (ContinuousLinearMap.proj β : ((Fin M × r) ⊕ Unit → ℝ) →L[ℝ] ℝ)) x := by
  rcases α with p | p
  · by_cases hp : p.1 ∈ E
    · have a : HasFDerivAt (fun x : (Fin M × r) ⊕ Unit → ℝ => h.f1 p.2 (y p.1) (fun α => x (.inl (p.1, α))))
          ((∑ β, h.f2 p.2 β (y p.1) (fun α => x (.inl (p.1, α))) • (ContinuousLinearMap.proj β : (r → ℝ) →L[ℝ] ℝ)).comp (pickL p.1)) x := by
        have := (h.der2 p.2 (y p.1) (pickL p.1 x)).comp x (pickL p.1).hasFDerivAt
        exact this
      have e : rowsum1 h E (.inl p) y = fun x : (Fin M × r) ⊕ Unit → ℝ => h.f1 p.2 (y p.1) (fun α => x (.inl (p.1, α))) := by funext x; simp [rowsum1, hp]
      rw [e]
      refine a.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have ev : (∑ β, rowsum2 h E (.inl p) β y x • (ContinuousLinearMap.proj β : ((Fin M × r) ⊕ Unit → ℝ) →L[ℝ] ℝ)) v = ∑ β, rowsum2 h E (.inl p) β y x * v β := by
        simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [ev, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single p.1 (fun i _ hi => Finset.sum_eq_zero fun β _ => by simp [rowsum2, hi]) (by simp)]
      simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, rowsum2, hp, and_self, if_true, zero_mul, Finset.sum_const_zero, add_zero]
      rfl
    · have e : rowsum1 h E (.inl p) y = fun _ => 0 := by funext x; simp [rowsum1, hp]
      rw [e]
      refine (hasFDerivAt_const (0:ℝ) x).congr_fderiv ?_
      symm
      refine Finset.sum_eq_zero fun β _ => ?_
      rcases β with q | q <;> simp [rowsum2, hp]
  · refine (hasFDerivAt_const (1:ℝ) x).congr_fderiv ?_
    symm
    exact Finset.sum_eq_zero fun β _ => by simp [rowsum2]
end rowsum

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} (P : Rig r k) {M N : ℕ} {X : Type} [Fintype X]

/-- The direction of the linear field is a rotation. -/
theorem fld_turn (θ : ℝ) (U : Matrix (Fin N) r ℝ) (m : Coef (Site M N r X) k) : pair (P.fld X M θ U) m = Real.cos θ * pair (P.fld X M 0 U) m := by
  rw [fld_pair, fld_pair, Real.cos_zero, one_mul]

theorem row_turn (θ : ℝ) (U : Matrix (Fin N) r ℝ) (i : Fin M) (α : r) (m : Coef (Site M N r X) k) :
    pair (P.row X M θ U i α) m = Real.sin θ * pair (P.row X M (Real.pi / 2) U i α) m + Real.cos θ * pair (P.row X M 0 U i α) m := by
  rw [row_pair, row_pair, row_pair, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_zero, Real.cos_zero]; ring

/-- The two directions of the inputs. -/
def spinor (X : Type) [Fintype X] (Q : Type) (u : Matrix (Fin N) r ℝ) : ((Fin M × r) ⊕ Unit) × Bool → Coef (Site M N r X ⊕ Q) k
  | (.inl p, true) => wide Q (P.row X M (Real.pi / 2) u p.1 p.2)
  | (.inl p, false) => wide Q (P.row X M 0 u p.1 p.2)
  | (.inr _, true) => 0
  | (.inr _, false) => wide Q (P.fld X M 0 u)

variable {Q : Type} [Fintype Q]
theorem spinor_orth (d : ℕ) (α β : (Fin M × r) ⊕ Unit) (u u' : Matrix (Fin N) r ℝ) : meet d (P.spinor X Q u (α, true)) (P.spinor X Q u' (β, false)) = 0 := by
  rcases α with p | p <;> rcases β with q | q
  · simp only [spinor]
    rw [wide_meet]
    refine meet_zero d fun l x => ?_
    rcases x with x | x | x <;> simp [row]
  · simp only [spinor]
    rw [wide_meet]
    refine meet_zero d fun l x => ?_
    rcases x with x | x | x <;> simp [row, fld]
  · exact meet_zero d fun l x => by simp [spinor]
  · exact meet_zero d fun l x => by simp [spinor]
end Rig

theorem const_press {k : ℕ} {s : Fin k → ℝ} {ι : Type} [Fintype ι] (c : Bush (gauss ι) k s) {P₀ U : Type} [MeasurableSpace P₀] [MeasurableSpace U] {ρ : Measure U} [IsProbabilityMeasure ρ]
    {H H' : P₀ × (Fin k → ι → ℝ) → U → ℝ} {a : ℝ} (h : ∀ z u, H' z u = H z u + a) (ω : P₀ × c.A) (hp : 0 < ∫ z, Real.exp (c.energy H ω z) ∂c.base ρ) : c.press ρ H' ω = c.press ρ H ω + a := by
  have e (z) : Real.exp (c.energy H' ω z) = Real.exp a * Real.exp (c.energy H ω z) := by
    rw [← Real.exp_add]; congr 1; simp only [Bush.energy, h]; ring
  rw [Bush.press, Bush.press]
  simp only [e]
  rw [integral_const_mul, Real.log_mul (Real.exp_pos a).ne' hp.ne', Real.log_exp, add_comm]

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The same system at another angle. -/
abbrev turn (θ : ℝ) : Scene r s M N X Y J := { S with θ := θ }

/-- The perturbation as a function of the marks. -/
def stirs (m : Coef S.Marks k) (u : St N r) : ℝ := ∑ j, S.x j * pair ((S.sys ∅).t j u) m

theorem sys_H (θ : ℝ) (E : Finset (Fin M)) (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (u : St N r) :
    ((S.turn θ).sys E).H S.x z u = S.P.net X θ S.h E z.1.1 (fun i x => (Fin.cons z.1.2 z.2 : Coef S.Marks k) i (.inl x)) (fr u) + S.stirs (Fin.cons z.1.2 z.2) u := rfl

/-- The exchange of all inputs. -/
def swing (E : Finset (Fin M)) : Swing S.Marks k (Fin M → Y) (St N r) ((Fin M × r) ⊕ Unit) where
  H _ m u := S.stirs m u
  H_meas := Finset.measurable_fun_sum _ fun j _ => (((S.sys ∅).pair_meas j).comp (measurable_fst.snd.prodMk measurable_snd)).const_mul _
  e := 0
  C := (∑ j, |S.x j|) * (S.sys ∅).D
  C0 := mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (S.sys ∅).D0
  grow _ m u := by
    rw [zero_add, mul_assoc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((S.sys ∅).pair_le j u m) (abs_nonneg _)
  dir q u := S.P.spinor X (Rig.Slots N S.l) (fr u) q
  dir_meas q := by
    refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun x => ?_
    have mu (a : Fin N) (i : r) : Measurable fun u : St N r => fr u a i := fr_meas a i
    rcases q with ⟨p | p, _ | _⟩ <;> rcases x with (x | x | x | x) | x
    all_goals simp only [Rig.spinor, wide, Rig.row, Rig.fld, Sum.elim_inl, Sum.elim_inr, mul_apply, Pi.zero_apply]
    all_goals first
      | exact measurable_const
      | exact ((Finset.measurable_fun_sum _ fun γ _ => (mu _ γ).mul_const _).const_mul _).const_mul _
      | (split_ifs <;> first | exact measurable_const | exact (mu _ _).const_mul _)
  orth d α β u u' := S.P.spinor_orth d α β _ _
  v := 1 + N * S.P.vol
  v_le q u := by
    have v0 : 0 ≤ N * S.P.vol := mul_nonneg (Nat.cast_nonneg _) S.P.vol_nonneg
    rcases q with ⟨p | p, _ | _⟩ <;> simp only [Rig.spinor]
    · rw [wide_meet, Rig.row_diag, one_apply_eq]; linarith
    · rw [wide_meet, Rig.row_diag, one_apply_eq]; linarith
    · rw [wide_meet]; exact (S.P.fld_size 0 u).trans (by linarith)
    · rw [meet_zero k fun l x => by simp]; linarith
  calm q u d ε _ m u' := by
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine (Fintype.sum_sum_type _).trans (Eq.trans ?_ (Fintype.sum_sum_type _).symm)
    have z (x : Rig.Slots N S.l) : S.P.spinor X (Rig.Slots N S.l) (fr u) q i (.inr x) = 0 := by rcases q with ⟨p | p, _ | _⟩ <;> rfl
    simp only [Scene.sys, Rig.rig_t_inl, zero_mul, z, mul_zero, ite_self, add_zero]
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
  L := S.h.L + 1 + N * S.P.vol
  L0 := by
    have v0 : 0 ≤ N * S.P.vol := mul_nonneg (Nat.cast_nonneg _) S.P.vol_nonneg
    linarith [S.h.L0]
  f1_le α y x := by
    have v0 : 0 ≤ N * S.P.vol := mul_nonneg (Nat.cast_nonneg _) S.P.vol_nonneg
    have l := S.h.L0
    rcases α with p | p <;> simp only [rowsum1]
    · split_ifs
      · exact (S.h.f1_le _ _ _).trans (by linarith)
      · rw [abs_zero]; linarith
    · rw [abs_one]; linarith
  f2_le α β y x := by
    have v0 : 0 ≤ N * S.P.vol := mul_nonneg (Nat.cast_nonneg _) S.P.vol_nonneg
    have l := S.h.L0
    have z : |(0:ℝ)| ≤ S.h.L + 1 + N * S.P.vol := by rw [abs_zero]; linarith
    rcases α with p | p <;> rcases β with q | q <;> simp only [rowsum2]
    · split_ifs
      · exact (S.h.f2_le _ _ _ _).trans (by linarith)
      · exact z
    all_goals exact z
  w _ := N * S.P.vol / 2
  w_meas := measurable_const
  w_le _ := by
    have v0 : 0 ≤ N * S.P.vol := mul_nonneg (Nat.cast_nonneg _) S.P.vol_nonneg
    rw [abs_of_nonneg (by linarith)]; linarith [S.h.L0]

theorem swing_feed (E : Finset (Fin M)) (θ : ℝ) (u : St N r) (m : Coef S.Marks k) (i : Fin M) (α : r) :
    (S.swing E).feed θ (.inl (i, α)) u m = pair (wide (Rig.Slots N S.l) (S.P.row X M θ (fr u) i α)) m := by
  change Real.sin θ * pair (wide _ (S.P.row X M (Real.pi / 2) (fr u) i α)) m + Real.cos θ * pair (wide _ (S.P.row X M 0 (fr u) i α)) m = _
  rw [wide_pair, wide_pair, wide_pair, S.P.row_turn θ]

theorem swing_fld (E : Finset (Fin M)) (θ : ℝ) (u : St N r) (m : Coef S.Marks k) :
    (S.swing E).feed θ (.inr ()) u m = pair (wide (Rig.Slots N S.l) (S.P.fld X M θ (fr u))) m := by
  change Real.sin θ * pair 0 m + Real.cos θ * pair (wide _ (S.P.fld X M 0 (fr u))) m = _
  have z : pair (0 : Coef S.Marks k) m = 0 := by simp [pair]
  rw [wide_pair, wide_pair, S.P.fld_turn θ, z, mul_zero, zero_add]

theorem swing_full (E : Finset (Fin M)) (θ : ℝ) (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (u : St N r) :
    (S.swing E).full θ z u = ((S.turn θ).sys E).H S.x z u + Real.sin θ ^ 2 * (N * S.P.vol / 2) := by
  rw [sys_H, Swing.full, Rig.net]
  change S.stirs (Fin.cons z.1.2 z.2) u + (∑ i ∈ E, S.h.f (z.1.1 i) (fun α => (S.swing E).feed θ (.inl (i, α)) u (Fin.cons z.1.2 z.2)) + (S.swing E).feed θ (.inr ()) u (Fin.cons z.1.2 z.2) + _) = _
  have w : (S.swing E).w u = N * S.P.vol / 2 := rfl
  simp only [swing_feed, swing_fld, wide_pair, w]
  ring
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.rowsum_der
#print axioms Projection.Gibbs.rowsum_der2
#print axioms Projection.Gibbs.Scene.swing_full
