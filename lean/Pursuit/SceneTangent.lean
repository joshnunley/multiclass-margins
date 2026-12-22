import Pursuit.SceneTurn
/-! **The tangent identity in terms of overlaps.** One row at a time is replaced by its mean on the tree.
What is left is an identity for the overlaps of three replicas, with an error that is controlled by
the distance of the covariance of a row from its path and by the size of the perturbations. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- The averages of a system are integrals for one law of the randomness and the replicas. -/
theorem Plain.joint {ι : Type} [Fintype ι] {k M : ℕ} {Y U κ : Type} [MeasurableSpace Y] [MeasurableSpace U] [Fintype κ] (P : Plain ι k M Y U κ)
    {s : Fin k → ℝ} (c : Bush (gauss ι) k s) (σ : Measure (Fin M → Y)) [IsProbabilityMeasure σ] (ρ : Measure U) [IsProbabilityMeasure ρ] (n : ℕ) :
    ∃ Q : Measure ((((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin n → c.J × U)), IsProbabilityMeasure Q ∧
      ∀ Φ : (((Fin M → Y) × (ι → ℝ)) × c.A) → (Fin n → c.J × U) → ℝ, Measurable (Function.uncurry Φ) → (∃ K, ∀ ω z, |Φ ω z| ≤ K) → P.av c σ ρ n Φ = ∫ p, Φ p.1 p.2 ∂Q := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne : NeZero (c.base ρ) := Rung.base_ne c
  obtain ⟨j⟩ : Nonempty c.J := inferInstance
  have hτ : Measurable fun _ : Unit => (j, (0 : Coef ι k)) := measurable_const
  let e := P.energy c hτ le_rfl (B := 0) (fun _ _ _ => by simp) hW ρ
  have mw : Measurable fun p : (((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin n → c.J × U) => ENNReal.ofReal (e.W n p) := e.W_meas.ennreal_ofReal
  have key (Φ : (((Fin M → Y) × (ι → ℝ)) × c.A) → (Fin n → c.J × U) → ℝ) (m : Measurable (Function.uncurry Φ)) (h : ∃ K, ∀ ω z, |Φ ω z| ≤ K) :
      P.av c σ ρ n Φ = ∫ p, Φ p.1 p.2 ∂(Energy.ref (ψ.pull hτ) (c.base ρ) n).withDensity fun p => ENNReal.ofReal (e.W n p) := by
    obtain ⟨K, hK⟩ := h
    have a := e.av_eq (Φ := Φ) (e.int_bdd m fun p => hK p.1 p.2)
    have b := P.energy_av c hτ le_rfl (B := 0) (fun _ _ _ => by simp) hW ρ n Φ
    rw [integral_withDensity_eq_integral_toReal_smul mw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine b.symm.trans (a.symm.trans (integral_congr_ae (Eventually.of_forall fun p => ?_)))
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (e.W_nonneg _)]
  refine ⟨_, ⟨?_⟩, key⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, ← ofReal_integral_eq_lintegral_ofReal e.W_int (Eventually.of_forall e.W_nonneg)]
  have a := e.av_eq (n := n) (Φ := fun _ _ => 1) (by simpa using e.W_int)
  have b : e.av n (fun _ _ => 1) = 1 := by
    have : ∀ᵐ ω ∂(ψ.pull hτ).P, ∫ _s : Fin n → c.J × U, (1:ℝ) ∂(Measure.pi fun _ => e.gibbs ω) = 1 := by
      filter_upwards [e.fin] with ω h
      have := Energy.Fine.prob e h
      simp
    rw [Energy.av, integral_congr_ae this]; simp
  rw [b] at a
  simp only [mul_one] at a
  rw [a, ENNReal.ofReal_one]

/-- Bounded third derivatives of a potential. -/
structure Sharp {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] (h : Pot Y κ) where
  f3 : κ → κ → κ → Y → (κ → ℝ) → ℝ
  f3_meas : ∀ α β γ, Measurable (Function.uncurry (f3 α β γ))
  der3 : ∀ α β y x, HasFDerivAt (h.f2 α β y) (∑ γ, f3 α β γ y x • (ContinuousLinearMap.proj γ : (κ → ℝ) →L[ℝ] ℝ)) x
  K : ℝ
  K0 : 0 ≤ K
  f3_le : ∀ α β γ y x, |f3 α β γ y x| ≤ K

/-- The scale of the first derivatives. -/
def Pot.tone {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] (h : Pot Y κ) : ℝ := (2 * (h.L + 1))⁻¹

theorem Pot.tone_pos {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] (h : Pot Y κ) : 0 < h.tone := inv_pos.mpr (by linarith [h.L0])

theorem Pot.tone_le {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] (h : Pot Y κ) : h.tone ≤ 1 := inv_le_one_of_one_le₀ (by linarith [h.L0])

/-- A first derivative as a test function. -/
def Sharp.gauge {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] {h : Pot Y κ} (t : Sharp h) (α : κ) : Gauge Y κ where
  q y x := h.tone * h.f1 α y x
  q1 β y x := h.tone * h.f2 α β y x
  q2 β γ y x := h.tone * t.f3 α β γ y x
  q_meas := (h.f1_meas α).const_mul _
  q1_meas β := (h.f2_meas α β).const_mul _
  q2_meas β γ := (t.f3_meas α β γ).const_mul _
  der1 y x := by
    refine ((h.der2 α y x).const_mul h.tone).congr_fderiv ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_smul]
  der2 β y x := by
    refine ((t.der3 α β y x).const_mul h.tone).congr_fderiv ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [smul_smul]
  R := h.L + t.K
  R0 := add_nonneg h.L0 t.K0
  q_le y x := by
    rw [abs_mul, abs_of_pos h.tone_pos, Pot.tone, inv_mul_eq_div, div_le_iff₀ (by linarith [h.L0])]
    linarith [h.f1_le α y x]
  q1_le β y x := by
    rw [abs_mul, abs_of_pos h.tone_pos]
    exact ((mul_le_mul h.tone_le (h.f2_le α β y x) (abs_nonneg _) zero_le_one).trans (one_mul _).le).trans (le_add_of_nonneg_right t.K0)
  q2_le β γ y x := by
    rw [abs_mul, abs_of_pos h.tone_pos]
    exact ((mul_le_mul h.tone_le (t.f3_le α β γ y x) (abs_nonneg _) zero_le_one).trans (one_mul _).le).trans (le_add_of_nonneg_left h.L0)

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The covariance of a replica with a small rotation of the first one towards the second. -/
def body (E : Finset (Fin M)) (e : Mat r) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' w : S.c.J × St N r) : ℝ :=
  Real.sin S.θ ^ 2 * ∑ i ∈ E, ∑ α, ∑ β, veer e (fr z.2) (fr z'.2) (fr w.2) α β * (S.h.f1 α (ω.1.1 i) (S.input i ω z) * S.h.f1 β (ω.1.1 i) (S.input i ω w)) +
    (Real.cos S.θ ^ 2 * (N * (trail S.P.A (S.c.dist z.1 w.1) * veer e (fr z.2) (fr z'.2) (fr w.2)).trace) + S.ripple (S.c.dist z.1 w.1) ((fr z.2)ᵀ * fr w.2) (veer e (fr z.2) (fr z'.2) (fr w.2)))

theorem ripple_zero (d : ℕ) (R : Mat r) : S.ripple d R 0 = 0 := Finset.sum_eq_zero fun j _ => by rw [map_zero, mul_zero, mul_zero, mul_zero]

theorem body_self (E : Finset (Fin M)) (e : Mat r) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' : S.c.J × St N r) : S.body E e ω z z' z = 0 := by
  rw [body, veer_self e (fr_unit _), S.ripple_zero]
  simp

/-- The derivatives of the energy along the directions of the rotation. -/
theorem total (E : Finset (Fin M)) (e : Mat r) (G : S.c.J → S.c.J → ℝ) (ω : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z z' w : S.c.J × St N r) :
    ∑ i, Plain.Smooth.fac (S.plain E) S.c G i ω z z' * (S.plain E).rise S.c ((S.smooth E).dirs S.c e) i ω z z' w = G z.1 z'.1 * S.body E e ω z z' w := by
  have hd : S.c.dist z.1 w.1 ≤ k := Stir.top_le S.c z.1 w.1
  have r0 : (S.plain E).rise S.c ((S.smooth E).dirs S.c e) none ω z z' w =
      Real.cos S.θ ^ 2 * (N * (trail S.P.A (S.c.dist z.1 w.1) * veer e (fr z.2) (fr z'.2) (fr w.2)).trace) + S.ripple (S.c.dist z.1 w.1) ((fr z.2)ᵀ * fr w.2) (veer e (fr z.2) (fr z'.2) (fr w.2)) := by
    change ∑ i ∈ E, ∑ β, S.h.f1 β (ω.1.1 i) _ * meet (S.c.dist z.1 w.1) (fderiv ℝ S.ray3 (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray1 i β (fr w.2)) +
      meet (S.c.dist z.1 w.1) (fderiv ℝ S.ray3 (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray3 (fr w.2)) = _
    simp only [S.slide31, mul_zero, Finset.sum_const_zero, zero_add]
    rw [S.slide3 _ _ _ hd, veer_eq]
  have r1 (i : Fin M) (α : r) : (S.plain E).rise S.c ((S.smooth E).dirs S.c e) (some (i, α)) ω z z' w =
      if i ∈ E then ∑ β, S.h.f1 β (ω.1.1 i) (S.input i ω w) * (Real.sin S.θ ^ 2 * veer e (fr z.2) (fr z'.2) (fr w.2) α β) else 0 := by
    change ∑ i' ∈ E, ∑ β, S.h.f1 β (ω.1.1 i') (S.input i' ω w) * meet (S.c.dist z.1 w.1) (fderiv ℝ (S.ray1 i α) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray1 i' β (fr w.2)) +
      meet (S.c.dist z.1 w.1) (fderiv ℝ (S.ray1 i α) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray3 (fr w.2)) = _
    rw [S.slide13, add_zero]
    have q (i' : Fin M) : ∑ β, S.h.f1 β (ω.1.1 i') (S.input i' ω w) * meet (S.c.dist z.1 w.1) (fderiv ℝ (S.ray1 i α) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray1 i' β (fr w.2)) =
        if i = i' then ∑ β, S.h.f1 β (ω.1.1 i') (S.input i' ω w) * (Real.sin S.θ ^ 2 * veer e (fr z.2) (fr z'.2) (fr w.2) α β) else 0 := by
      split_ifs with h
      · refine Finset.sum_congr rfl fun β _ => ?_
        rw [S.slide1, if_pos h, veer_eq]
      · refine Finset.sum_eq_zero fun β _ => ?_
        rw [S.slide1, if_neg h, mul_zero]
    rw [Finset.sum_congr rfl fun i' _ => q i', Finset.sum_ite_eq]
  have r2 : ∑ p : Fin M × r, Plain.Smooth.fac (S.plain E) S.c G (some p) ω z z' * (S.plain E).rise S.c ((S.smooth E).dirs S.c e) (some p) ω z z' w =
      G z.1 z'.1 * (Real.sin S.θ ^ 2 * ∑ i ∈ E, ∑ α, ∑ β, veer e (fr z.2) (fr z'.2) (fr w.2) α β * (S.h.f1 α (ω.1.1 i) (S.input i ω z) * S.h.f1 β (ω.1.1 i) (S.input i ω w))) := by
    rw [Fintype.sum_prod_type]
    simp only [r1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E), Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ E), add_zero, Finset.filter_univ_mem, Finset.mul_sum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : i ∈ (S.plain E).E := hi
      change (if i ∈ (S.plain E).E then G z.1 z'.1 * S.h.f1 α (ω.1.1 i) (S.input i ω z) else 0) * _ = _
      rw [if_pos h1, if_pos hi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ => by ring
    · intro i hi
      exact Finset.sum_eq_zero fun α _ => by rw [if_neg (Finset.mem_filter.mp hi).2, mul_zero]
  rw [Fintype.sum_option, r0, r2, body]
  change G z.1 z'.1 * _ + _ = _
  ring

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [MeasurableSpace r] [MeasurableSingletonClass r]

/-- **The tangent identity of an interpolating system.** -/
theorem tangent (hρ : Rotation.Invariant (S.ρ.map fr)) (E : Finset (Fin M)) (e : Mat r) {G : S.c.J → S.c.J → ℝ} {C : ℝ} (hG : ∀ j j', |G j j'| ≤ C) :
    ((N:ℝ) - Fintype.card r) * S.av E 2 (fun _ z => G (z 0).1 (z 1).1 * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) =
      S.av E 3 fun ω z => G (z 0).1 (z 1).1 * (S.body E e ω (z 0) (z 1) (z 1) - 2 * S.body E e ω (z 0) (z 1) (z 2)) := by
  obtain ⟨B, B0, hB⟩ := (S.smooth E).bounded S.c e
  have t := (S.smooth E).tangent S.c hρ (Measure.pi fun _ : Fin M => S.ν) e hG B0 hB fun i z z' i' α => by
    change meet k (fderiv ℝ (S.ray1 i.1 i.2) (fr z.2) (horizontal (fr z.2) (fr z'.2 * e))) (S.ray1 i' α (fr z.2)) = 0
    rw [S.slide1, veer_eq, veer_self e (fr_unit _)]
    simp
  rw [S.plain_av, S.plain_av] at t
  rw [t]
  congr 1
  funext ω z
  have a (w) := S.total E e G ω (z 0) (z 1) w
  have b : ∑ i, Plain.Smooth.fac (S.plain E) S.c G i ω (z 0) (z 1) * ((S.plain E).rise S.c ((S.smooth E).dirs S.c e) i ω (z 0) (z 1) (z 0) +
      (S.plain E).rise S.c ((S.smooth E).dirs S.c e) i ω (z 0) (z 1) (z 1) - 2 * (S.plain E).rise S.c ((S.smooth E).dirs S.c e) i ω (z 0) (z 1) (z 2)) =
      G (z 0).1 (z 1).1 * S.body E e ω (z 0) (z 1) (z 0) + G (z 0).1 (z 1).1 * S.body E e ω (z 0) (z 1) (z 1) - 2 * (G (z 0).1 (z 1).1 * S.body E e ω (z 0) (z 1) (z 2)) := by
    rw [← a, ← a, ← a, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [b, S.body_self]; ring
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Plain.joint
#print axioms Projection.Gibbs.Scene.tangent
