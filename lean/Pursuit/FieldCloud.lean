import Pursuit.FieldMake
import Pursuit.RankSeparate
import Pursuit.RankSource
/-! Gaussian marks on the points of a ranked Poisson process, and the growth condition on leaf
energies that keeps the recursion finite. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {Y T : Type} [MeasurableSpace Y] [MeasurableSpace T]

/-- Points and marks as one list of pairs. -/
def packs (Y : Type) [MeasurableSpace Y] : (ℕ → ℝ) × (ℕ → Y) ≃ᵐ Cloud Y where
  toFun := Rank.pack
  invFun := Rank.unpack
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  measurable_invFun := Rank.unpack_meas

/-- The field at one child of a point process with independent marks. -/
def Field.cloud {s : ℝ} (d : Rank.Source s) (φ : Field Y T) : Field (Cloud Y) (ℕ × T) :=
  have : IsProbabilityMeasure (d.χ.map (logs : Cloud Rank.Circle → ℕ → ℝ)) :=
    Measure.isProbabilityMeasure_map (Rank.unpack_meas.fst.aemeasurable)
  (((Field.zero (d.χ.map (logs : Cloud Rank.Circle → ℕ → ℝ)) Unit).prod (Field.many ℕ φ)).carry (packs Y)).pull
    (τ := fun t : ℕ × T => ((), t)) (measurable_const.prodMk measurable_id)

theorem Field.cloud_g {s : ℝ} (d : Rank.Source s) (φ : Field Y T) (a : Cloud Y) (u : ℕ × T) : (φ.cloud d).g a u = φ.g (a u.1).1 u.2 :=
  zero_add _

theorem Field.cloud_size {s : ℝ} (d : Rank.Source s) (φ : Field Y T) (u : ℕ × T) : (φ.cloud d).size u = φ.size u.2 := zero_add _

theorem Field.cloud_move {s : ℝ} (d : Rank.Source s) (φ : Field Y T) (ε : ℝ) (a : Cloud Y) (u : ℕ × T) (n : ℕ) :
    (φ.cloud d).move ε u a n = (if n = u.1 then φ.move ε u.2 (a n).1 else (a n).1, (a n).2) := by
  change (Function.update (fun i => (a i).1) u.1 (φ.move ε u.2 (a u.1).1) n, (a n).2) = _
  by_cases h : n = u.1
  · subst h; simp
  · simp [h]

theorem Field.cloud_law {s : ℝ} (d : Rank.Source s) (hs : 0 < s) (φ : Field Y T) [StandardBorelSpace Y] [Nonempty Y] :
    have := φ.prob
    (φ.cloud d).P = Renewal.cloudLaw s φ.P := by
  have := φ.prob
  exact (Rank.packed d hs (Renewal.process hs φ.P)).map_eq

/-! Growth. -/
variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P] {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

/-- All exponential moments are finite. -/
structure Light (κ : Measure X) (b : X → ℝ) : Prop where
  meas : Measurable b
  nonneg : ∀ x, 0 ≤ b x
  fin : ∀ r : ℝ, Integrable (fun x => Real.exp (r * b x)) κ

/-- A leaf energy that grows at most like a sum of light functions of the marks. -/
structure Tame (b : X → ℝ) {k : ℕ} (a : P → ℝ) (f : P × (Fin k → X) → ℝ) : Prop where
  meas : Measurable f
  grow : ∀ p x, |f (p, x)| ≤ a p + ∑ i, b (x i)

/-- One step of the recursion for an energy with light growth. -/
theorem Light.step (h : Light κ b) {s : ℝ} (hs : 0 < s) {g : X → ℝ} (hg : Measurable g) {a : ℝ} (ha : ∀ x, |g x| ≤ a + b x) :
    FiniteStep s κ g ∧ |up s κ g| ≤ a + (|Real.log (∫ x, Real.exp (s * b x) ∂κ)| + |Real.log (∫ x, Real.exp (-s * b x) ∂κ)|) / s := by
  have hi : Integrable (fun x => Real.exp (s * g x)) κ := by
    refine ((h.fin s).const_mul (Real.exp (s * a))).mono' (hg.const_mul s).exp.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (ha x)).2 hs.le)
  have st : FiniteStep s κ g := ⟨hs, hg, hi⟩
  refine ⟨st, ?_⟩
  have pos (r : ℝ) : 0 < ∫ x, Real.exp (r * b x) ∂κ := (FiniteStep.Z_pos (s := 1) (f := fun x => r * b x) ⟨one_pos, h.meas.const_mul r, by simpa using h.fin r⟩).trans_eq
    (integral_congr_ae (Eventually.of_forall fun x => by simp))
  have u : Z s κ g ≤ Real.exp (s * a) * ∫ x, Real.exp (s * b x) ∂κ := by
    rw [← integral_const_mul]
    refine integral_mono hi ((h.fin s).const_mul _) fun x => ?_
    simp only
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mp (ha x)).2 hs.le)
  have l : Real.exp (-(s * a)) * (∫ x, Real.exp (-s * b x) ∂κ) ≤ Z s κ g := by
    rw [← integral_const_mul]
    refine integral_mono ((h.fin (-s)).const_mul _) hi fun x => ?_
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (abs_le.mp (ha x)).1 hs.le
    linarith
  have u' := Real.log_le_log st.Z_pos u
  have l' := Real.log_le_log (mul_pos (Real.exp_pos _) (pos _)) l
  rw [Real.log_mul (Real.exp_pos _).ne' (pos _).ne', Real.log_exp] at u' l'
  rw [up, abs_div, abs_of_pos hs, div_le_iff₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := neg_abs_le (Real.log (∫ x, Real.exp (-s * b x) ∂κ)); have := abs_nonneg (Real.log (∫ x, Real.exp (s * b x) ∂κ)); linarith
  · have := le_abs_self (Real.log (∫ x, Real.exp (s * b x) ∂κ)); have := abs_nonneg (Real.log (∫ x, Real.exp (-s * b x) ∂κ)); linarith

/-- Attach the first mark to the common data. -/
def shift {k : ℕ} (f : P × (Fin (k + 1) → X) → ℝ) (z : (P × X) × (Fin k → X)) : ℝ := f (z.1.1, Fin.cons z.1.2 z.2)

theorem cons_meas {k : ℕ} : Measurable fun z : X × (Fin k → X) => (Fin.cons z.1 z.2 : Fin (k + 1) → X) :=
  measurable_pi_lambda _ fun i => Fin.cases (by simpa using measurable_fst) (fun i => by simp only [Fin.cons_succ]; exact (measurable_pi_apply i).comp measurable_snd) i

theorem Tame.shift {k : ℕ} {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (h : Tame b a f) :
    Tame b (fun z : P × X => a z.1 + b z.2) (Gibbs.shift f) where
  meas := h.meas.comp (measurable_fst.fst.prodMk (cons_meas.comp (measurable_fst.snd.prodMk measurable_snd)))
  grow p x := by
    have := h.grow p.1 (Fin.cons p.2 x)
    rwa [Fin.sum_univ_succ, Fin.cons_zero, ← add_assoc, Finset.sum_congr rfl fun i _ => by rw [Fin.cons_succ]] at this

/-- The value at the root, by successive log moments from the last mark to the first. -/
def value (κ : Measure X) : (k : ℕ) → (Fin k → ℝ) → {P : Type} → (P × (Fin k → X) → ℝ) → P → ℝ
  | 0, _, _, f => fun p => f (p, Fin.elim0)
  | k + 1, s, _, f => fun p => up (s 0) κ fun x => value κ k (Fin.tail s) (shift f) (p, x)

theorem value_ok (h : Light κ b) (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i) : ∃ C : ℝ, ∀ {P : Type} [MeasurableSpace P] {a : P → ℝ}
    {f : P × (Fin k → X) → ℝ}, Tame b a f → Measurable (value κ k s f) ∧ ∀ p, |value κ k s f p| ≤ a p + C := by
  induction k with
  | zero =>
    refine ⟨0, fun {P} _ a f hf => ⟨hf.meas.comp (measurable_id.prodMk measurable_const), fun p => ?_⟩⟩
    simpa [value] using hf.grow p Fin.elim0
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih (Fin.tail s) fun i => hs _
    refine ⟨C + (|Real.log (∫ x, Real.exp (s 0 * b x) ∂κ)| + |Real.log (∫ x, Real.exp (-s 0 * b x) ∂κ)|) / s 0, fun {P} _ a f hf => ?_⟩
    obtain ⟨m, e⟩ := hC hf.shift
    refine ⟨recursion_meas (s 0) (Kernel.const P κ) m, fun p => ?_⟩
    have := (h.step (hs 0) (m.comp measurable_prodMk_left) (a := a p + C) fun x => (e (p, x)).trans (by simp only; linarith)).2
    exact this.trans (by linarith)
end Projection.Gibbs
#print axioms Projection.Gibbs.Field.cloud_law
#print axioms Projection.Gibbs.value_ok
