import Pursuit.PlainPart
import Pursuit.FrameIntegral
/-! **The rotation identity in a system with rows.** The state is a frame with a leaf, and the law of
the frame does not change under rotations. A small rotation of the frame of the first replica towards
the second one gives an identity for the Gibbs average at each realization. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

variable {N : ℕ} {r : Type} [Fintype r] [DecidableEq r]

theorem fr_all [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] : Measurable (fr (N := N) (r := r)) := by
  have c : Continuous fun f : Fin N → r → ℝ => (of f : Matrix (Fin N) r ℝ) := continuous_id
  exact c.measurable.comp measurable_subtype_coe

/-- An entry is at most the operator norm. -/
theorem entry_le {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ := by
  have h := A.l2_opNorm_mulVec (EuclideanSpace.single j (1:ℝ))
  have o : ‖EuclideanSpace.single j (1:ℝ)‖ = 1 := by simp
  rw [o, mul_one] at h
  have a := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ (EuclideanSpace.single j (1:ℝ)).ofLp)) i
  refine le_trans (le_of_eq ?_) (a.trans h)
  simp

theorem trace_le (A : Mat r) : |A.trace| ≤ Fintype.card r * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => entry_le A i i).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The linear form as a function of the direction. -/
def pairL {ι : Type} [Fintype ι] {k : ℕ} (m : Coef ι k) : Coef ι k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun t => pair t m
      map_add' := fun t u => by simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun a t => by simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }

theorem pairL_apply {ι : Type} [Fintype ι] {k : ℕ} (m t : Coef ι k) : pairL m t = pair t m := rfl

namespace Plain
variable {ι : Type} [Fintype ι] {k M : ℕ} {Y κ : Type} [MeasurableSpace Y] [Fintype κ]

/-- The directions as smooth functions of a matrix. -/
structure Smooth (P : Plain ι k M Y (St N r) κ) where
  R : Fin M → κ → Matrix (Fin N) r ℝ → Coef ι k
  dR : Fin M → κ → Matrix (Fin N) r ℝ → Matrix (Fin N) r ℝ →L[ℝ] Coef ι k
  R_der : ∀ i α W, HasFDerivAt (R i α) (dR i α W) W
  R_cont : ∀ i α, Continuous (dR i α)
  Λ : Matrix (Fin N) r ℝ → Coef ι k
  dΛ : Matrix (Fin N) r ℝ → Matrix (Fin N) r ℝ →L[ℝ] Coef ι k
  Λ_der : ∀ W, HasFDerivAt Λ (dΛ W) W
  Λ_cont : Continuous dΛ
  R_eq : ∀ i α u, P.R i α u = R i α (fr u)
  Λ_eq : ∀ u, P.Λ u = Λ (fr u)

variable {P : Plain ι k M Y (St N r) κ} (S : P.Smooth) {s : Fin k → ℝ} (c : Bush (gauss ι) k s)

namespace Smooth

/-- The inputs of a row at a matrix. -/
def inp (m : Coef ι k) (W : Matrix (Fin N) r ℝ) (i : Fin M) : κ → ℝ := fun α => pair (S.R i α W) m

/-- The energy at a matrix. -/
def en (y : Fin M → Y) (m : Coef ι k) (W : Matrix (Fin N) r ℝ) : ℝ := ∑ i ∈ P.E, P.h.f (y i) (S.inp m W i) + pair (S.Λ W) m

/-- Its derivative. -/
def den (y : Fin M → Y) (m : Coef ι k) (W : Matrix (Fin N) r ℝ) : Matrix (Fin N) r ℝ →L[ℝ] ℝ :=
  ∑ i ∈ P.E, ∑ α, P.h.f1 α (y i) (S.inp m W i) • (pairL m).comp (S.dR i α W) + (pairL m).comp (S.dΛ W)

theorem inp_der (m : Coef ι k) (W : Matrix (Fin N) r ℝ) (i : Fin M) : HasFDerivAt (fun W => S.inp m W i) (ContinuousLinearMap.pi fun α => (pairL m).comp (S.dR i α W)) W :=
  hasFDerivAt_pi.mpr fun α => by
    have a : HasFDerivAt (fun t : Coef ι k => pairL m t) (pairL m) (S.R i α W) := (pairL m).hasFDerivAt
    exact a.comp W (S.R_der i α W)

theorem en_der (y : Fin M → Y) (m : Coef ι k) (W : Matrix (Fin N) r ℝ) : HasFDerivAt (S.en y m) (S.den y m W) W := by
  have a : HasFDerivAt (fun t : Coef ι k => pairL m t) (pairL m) (S.Λ W) := (pairL m).hasFDerivAt
  have b : HasFDerivAt (fun W => pair (S.Λ W) m) ((pairL m).comp (S.dΛ W)) W := a.comp W (S.Λ_der W)
  have e (i : Fin M) : HasFDerivAt (fun W => P.h.f (y i) (S.inp m W i)) (∑ α, P.h.f1 α (y i) (S.inp m W i) • (pairL m).comp (S.dR i α W)) W := by
    refine ((P.h.der1 (y i) (S.inp m W i)).comp W (S.inp_der m W i)).congr_fderiv ?_
    ext X
    simp only [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.pi_apply]
  exact (HasFDerivAt.fun_sum fun i _ => e i).add b

theorem den_cont (y : Fin M → Y) (m : Coef ι k) : Continuous (S.den y m) := by
  have l {f : Matrix (Fin N) r ℝ → Matrix (Fin N) r ℝ →L[ℝ] Coef ι k} (hf : Continuous f) : Continuous fun W => (pairL m).comp (f W) :=
    (continuous_const (y := pairL m)).clm_comp hf
  refine Continuous.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun α _ => ?_) (l S.Λ_cont)
  have a : Continuous fun W => S.inp m W i := continuous_iff_continuousAt.mpr fun W => (S.inp_der m W i).continuousAt
  have b : Continuous (P.h.f1 α (y i)) := continuous_iff_continuousAt.mpr fun x => (P.h.der2 α (y i) x).continuousAt
  exact (b.comp a).smul (l (S.R_cont i α))

theorem inp_eq (m : Coef ι k) (u : St N r) (i : Fin M) : S.inp m (fr u) i = P.inp m u i :=
  funext fun α => congrArg (fun t => pair t m) (S.R_eq i α u).symm

theorem en_eq (y : Fin M → Y) (m : Coef ι k) (u : St N r) : S.en y m (fr u) = P.en y m u := by
  simp only [en, Plain.en, S.inp_eq, S.Λ_eq]

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] {ρ : Measure (St N r)} [IsProbabilityMeasure ρ]
  (hρ : Rotation.Invariant (ρ.map fr))

include hρ in
/-- One frame. -/
theorem frame_zero (y : Fin M → Y) (m : Coef ι k) (V : Matrix (Fin N) r ℝ) :
    ∫ u, Real.exp (P.en y m u) * (S.den y m (fr u) (horizontal (fr u) V) - ((N:ℝ) - Fintype.card r) * ((fr u)ᵀ * V).trace) ∂ρ = 0 := by
  have : IsProbabilityMeasure (ρ.map (fr (N := N) (r := r))) := Measure.isProbabilityMeasure_map fr_all.aemeasurable
  have a := hρ.gibbs (f := fun _ => 1) (D := fun _ => 0) (fun U => hasFDerivAt_const _ _) continuous_const (S.en_der y m) (S.den_cont y m) V
  have ce : Continuous (S.en y m) := continuous_iff_continuousAt.mpr fun W => (S.en_der y m W).continuousAt
  have ch : Continuous fun U : Matrix (Fin N) r ℝ => horizontal U V := (continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)).matrix_mul continuous_const
  have ct : Continuous fun U : Matrix (Fin N) r ℝ => (Uᵀ * V).trace := (continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_trace
  have cg : Continuous fun U : Matrix (Fin N) r ℝ => Real.exp (S.en y m U) * ((0 : Matrix (Fin N) r ℝ →L[ℝ] ℝ) (horizontal U V) + 1 * (S.den y m U (horizontal U V) - ((Fintype.card (Fin N) : ℝ) - Fintype.card r) * (Uᵀ * V).trace)) :=
    (Real.continuous_exp.comp ce).mul (continuous_const.add (continuous_const.mul (((S.den_cont y m).clm_apply ch).sub (continuous_const.mul ct))))
  rw [integral_map fr_all.aemeasurable cg.measurable.aestronglyMeasurable] at a
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) a
  simp only [S.en_eq, Fintype.card_fin, _root_.zero_apply, zero_add, one_mul]

include hρ in
/-- **The rotation identity at one realization.** -/
theorem turn_zero (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (G : c.J → c.J → ℝ) (e : Mat r) :
    ∫ z : Fin 2 → c.J × St N r, G (z 0).1 (z 1).1 * (S.den ω.1.1 (marks c ω (z 0).1) (fr (z 0).2) (horizontal (fr (z 0).2) (fr (z 1).2 * e)) -
      ((N:ℝ) - Fintype.card r) * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) ∂(Measure.pi fun _ => (c.base ρ).tilted (c.energy P.H ω)) = 0 := by
  set μ := (c.base ρ).tilted (c.energy P.H ω) with hμ
  have fin : IsZeroOrProbabilityMeasure μ := by rw [hμ]; infer_instance
  let Φ : c.J × St N r → c.J × St N r → ℝ := fun z z' => G z.1 z'.1 * (S.den ω.1.1 (marks c ω z.1) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e)) - ((N:ℝ) - Fintype.card r) * ((fr z.2)ᵀ * (fr z'.2 * e)).trace)
  have inner (z' : c.J × St N r) : ∫ z, Φ z z' ∂μ = 0 := by
    rw [hμ, integral_tilted]
    by_cases hi : Integrable (fun z => (Real.exp (c.energy P.H ω z) / ∫ x, Real.exp (c.energy P.H ω x) ∂c.base ρ) • Φ z z') (c.base ρ)
    swap
    · exact integral_undef hi
    rw [Bush.base] at hi ⊢
    rw [integral_prod _ hi]
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun j => ?_)) (integral_zero _ _)
    simp only
    set Z := ∫ x, Real.exp (c.energy P.H ω x) ∂(Measure.count.prod ρ) with hZ
    have f := S.frame_zero hρ ω.1.1 (marks c ω j) (fr z'.2 * e)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) (Eq.trans (integral_const_mul (c.w j (c.forget ω.2) / Z * G j z'.1) _) (by rw [f, mul_zero]))
    simp only [Φ, smul_eq_mul, Bush.energy, Real.exp_add, Real.exp_log (c.w0 _ _)]
    change c.w j (c.forget ω.2) * Real.exp (P.en ω.1.1 (marks c ω j) u) / Z * _ = _
    ring
  by_cases hi : Integrable (fun z : Fin 2 → c.J × St N r => Φ (z 0) (z 1)) (Measure.pi fun _ => μ)
  swap
  · exact integral_undef hi
  have mp := measurePreserving_finTwoArrow μ
  have hi' : Integrable (fun q : (c.J × St N r) × (c.J × St N r) => Φ q.1 q.2) (μ.prod μ) := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mp hi
  have x := mp.integral_comp (MeasurableEquiv.measurableEmbedding _) fun q : (c.J × St N r) × (c.J × St N r) => Φ q.1 q.2
  refine Eq.trans x ?_
  rw [integral_prod_symm _ hi']
  simp only [inner, integral_zero]

/-- The direction for each input, and one for the linear term. -/
def dirs (e : Mat r) (i : Option (Fin M × κ)) (z z' : c.J × St N r) : Coef ι k :=
  match i with
  | some i => S.dR i.1 i.2 (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))
  | none => S.dΛ (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))

/-- The factor for each input, and one for the linear term. -/
def fac (P : Plain ι k M Y (St N r) κ) (c : Bush (gauss ι) k s) (G : c.J → c.J → ℝ) (i : Option (Fin M × κ)) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z z' : c.J × St N r) : ℝ :=
  match i with
  | some i => if i.1 ∈ P.E then G z.1 z'.1 * P.h.f1 i.2 (ω.1.1 i.1) (P.inp (marks c ω z.1) z.2 i.1) else 0
  | none => G z.1 z'.1

theorem den_sum [DecidableEq κ] (G : c.J → c.J → ℝ) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z z' : c.J × St N r) (e : Mat r) :
    G z.1 z'.1 * S.den ω.1.1 (marks c ω z.1) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e)) = ∑ i, fac P c G i ω z z' * pair (S.dirs c e i z z') (marks c ω z.1) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type, den]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, pairL_apply, smul_eq_mul, S.inp_eq, fac, dirs]
  rw [mul_add, add_comm, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ P.E)]
  congr 1
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ P.E), add_zero, Finset.filter_univ_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [if_pos hi]; ring
  · intro i hi
    exact Finset.sum_eq_zero fun α _ => by rw [if_neg (Finset.mem_filter.mp hi).2, zero_mul]

variable (σ : Measure (Fin M → Y)) [IsProbabilityMeasure σ]

set_option maxHeartbeats 1000000 in
include hρ in
/-- **The tangent identity of a finite system.** -/
theorem tangent [DecidableEq κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (e : Mat r) {G : c.J → c.J → ℝ} {C : ℝ} (hG : ∀ j j', |G j j'| ≤ C) {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∀ i z z' l x, |S.dirs c e i z z' l x| ≤ B) (flat : ∀ (i : Fin M × κ) (z z' : c.J × St N r) i' α, meet k (S.dirs c e (some i) z z') (P.R i' α z.2) = 0) :
    ((N:ℝ) - Fintype.card r) * P.av c σ ρ 2 (fun _ z => G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) =
      P.av c σ ρ 3 fun ω z => ∑ i, fac P c G i ω (z 0) (z 1) * (P.rise c (S.dirs c e) i ω (z 0) (z 1) (z 0) + P.rise c (S.dirs c e) i ω (z 0) (z 1) (z 1) - 2 * P.rise c (S.dirs c e) i ω (z 0) (z 1) (z 2)) := by
  let _ : MeasurableSpace (Option (Fin M × κ)) := ⊤
  have : MeasurableSingletonClass (Option (Fin M × κ)) := ⟨fun _ => trivial⟩
  obtain ⟨j⟩ : Nonempty c.J := inferInstance
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hG j j)
  have frc : Measurable fun q : (c.J × St N r) × (c.J × St N r) => (fr q.1.2, fr q.2.2 * e) := by
    have a : Measurable fun W : Matrix (Fin N) r ℝ => W * e := (continuous_id.matrix_mul continuous_const).measurable
    exact (fr_all.comp measurable_fst.snd).prodMk (a.comp (fr_all.comp measurable_snd.snd))
  have ch : Continuous fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => horizontal q.1 q.2 := (continuous_const.sub (continuous_fst.matrix_mul continuous_fst.matrix_transpose)).matrix_mul continuous_snd
  have ht (i : Option (Fin M × κ)) : Measurable (Function.uncurry (S.dirs c e i)) := by
    have g {f : Matrix (Fin N) r ℝ → Matrix (Fin N) r ℝ →L[ℝ] Coef ι k} (hf : Continuous f) : Measurable fun q : (c.J × St N r) × (c.J × St N r) => f (fr q.1.2) (horizontal (fr q.1.2) (fr q.2.2 * e)) := by
      have a : Continuous fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => f q.1 (horizontal q.1 q.2) := (hf.comp continuous_fst).clm_apply ch
      have b : Measurable fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => f q.1 (horizontal q.1 q.2) := a.measurable
      exact b.comp frc
    rcases i with _ | i
    · exact g S.Λ_cont
    · exact g (S.R_cont i.1 i.2)
  have mG : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × St N r) × (c.J × St N r)) => G q.2.1.1 q.2.2.1 :=
    (measurable_of_countable fun q : c.J × c.J => G q.1 q.2).comp (measurable_snd.fst.fst.prodMk measurable_snd.snd.fst)
  have mF (i : Option (Fin M × κ)) : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × St N r) × (c.J × St N r)) => fac P c G i q.1 q.2.1 q.2.2 := by
    rcases i with _ | i
    · exact mG
    · simp only [fac]
      by_cases hi : i.1 ∈ P.E
      · simp only [hi, if_true]
        have a : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × St N r) × (c.J × St N r)) => P.inp (marks c q.1 q.2.1.1) q.2.1.2 i.1 :=
          (P.inp_at c i.1).comp (measurable_fst.prodMk measurable_snd.fst)
        have b : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × St N r) × (c.J × St N r)) => (q.1.1.1 i.1, P.inp (marks c q.1 q.2.1.1) q.2.1.2 i.1) :=
          ((measurable_pi_apply i.1).comp measurable_fst.fst.fst).prodMk a
        exact mG.mul ((P.h.f1_meas i.2).comp b)
      · simp only [hi, if_false]; exact measurable_const
  have bF (i : Option (Fin M × κ)) (ω z z') : |fac P c G i ω z z'| ≤ C * (1 + P.h.L) := by
    have L0 := P.h.L0
    rcases i with _ | i
    · exact (hG _ _).trans (le_mul_of_one_le_right C0 (by linarith))
    · simp only [fac]
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (hG _ _) ((P.h.f1_le _ _ _).trans (by linarith)) (abs_nonneg _) C0
      · rw [abs_zero]; exact mul_nonneg C0 (by linarith)
  obtain ⟨i1, i2⟩ := P.parts c ht B0 hB σ ρ mF bF fun i ω ω' z z' ε h1 h2 => by
    rcases i with _ | i
    · rfl
    · simp only [fac]
      split_ifs
      · rw [h1, h2]
        congr 2
        funext α
        have a := pair_shift (P.R i.1 α z.2) (marks c ω z.1) (S.dirs c e (some i) z z') k ε
        rw [flat i z z' i.1 α, mul_zero, add_zero] at a
        refine Eq.trans ?_ a
        congr 1
        funext l x
        rw [if_pos (Nat.lt_succ_iff.mp l.2)]
      · rfl
  refine Eq.trans ?_ i2
  have : ((N:ℝ) - Fintype.card r) * P.av c σ ρ 2 (fun _ z => G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) =
      ∫ ω, ((N:ℝ) - Fintype.card r) * ∫ z : Fin 2 → c.J × St N r, G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace ∂(Measure.pi fun _ => (c.base ρ).tilted (c.energy P.H ω)) ∂(σ.prod (gauss ι)).prod c.μ := (integral_const_mul _ _).symm
  rw [this]
  refine integral_congr_ae ?_
  filter_upwards [i1] with ω h1
  have a := S.turn_zero c hρ ω G e
  have mt : Measurable fun z : Fin 2 → c.J × St N r => G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace := by
    have p2 : Measurable fun z : Fin 2 → c.J × St N r => (z 0, z 1) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have a1 : Measurable fun q : (c.J × St N r) × (c.J × St N r) => G q.1.1 q.2.1 := (measurable_of_countable fun q : c.J × c.J => G q.1 q.2).comp (measurable_fst.fst.prodMk measurable_snd.fst)
    have a2 : Continuous fun q : Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ => (q.1ᵀ * q.2).trace := (continuous_fst.matrix_transpose.matrix_mul continuous_snd).matrix_trace
    exact (a1.mul (a2.measurable.comp frc)).comp p2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ z : Fin 2 → c.J × St N r, |G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace| ≤ K := by
    refine ⟨C * (Fintype.card r * ‖e‖), fun z => ?_⟩
    rw [abs_mul]
    refine mul_le_mul (hG _ _) ?_ (abs_nonneg _) C0
    rw [← Matrix.mul_assoc]
    refine (trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right (overlap_norm (fr_unit _) (fr_unit _)) (norm_nonneg _)).trans (one_mul _).le
  have fin : IsZeroOrProbabilityMeasure ((c.base ρ).tilted (c.energy P.H ω)) := by infer_instance
  have i3 : Integrable (fun z : Fin 2 → c.J × St N r => G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) (Measure.pi fun _ => (c.base ρ).tilted (c.energy P.H ω)) :=
    Integrable.of_bound mt.aestronglyMeasurable K (Eventually.of_forall hK)
  have x : ∫ z : Fin 2 → c.J × St N r, (∑ i, fac P c G i ω (z 0) (z 1) * pair (S.dirs c e i (z 0) (z 1)) (marks c ω (z 0).1) - ((N:ℝ) - Fintype.card r) * (G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace))
      ∂(Measure.pi fun _ => (c.base ρ).tilted (c.energy P.H ω)) = 0 := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) a
    simp only
    rw [← S.den_sum c G ω (z 0) (z 1) e]
    ring
  rw [integral_sub h1 (i3.const_mul _), integral_const_mul] at x
  linarith
end Smooth
end Plain
end Projection.Gibbs
#print axioms Projection.Gibbs.Plain.Smooth.frame_zero
#print axioms Projection.Gibbs.Plain.Smooth.turn_zero
#print axioms Projection.Gibbs.Plain.Smooth.tangent
