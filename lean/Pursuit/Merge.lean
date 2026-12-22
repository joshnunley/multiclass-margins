import Pursuit.Sched
import Pursuit.Predict
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
/-! Steps of equal mass compose by adding covariances. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem gau_conv {a b : Mt r} (ha : a.PosSemidef) (hb : b.PosSemidef) :
    (gau a).conv (gau b) = gau (a + b) := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_conv, charFun_multivariateGaussian ha, charFun_multivariateGaussian hb,
    charFun_multivariateGaussian (ha.add hb), ← Complex.exp_add]
  congr 1
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.add_mulVec, dotProduct_add]
  push_cast; ring

section Pure
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

theorem lm_conv {m : ℝ} {γ₁ γ₂ : Measure F} [IsProbabilityMeasure γ₁] [IsProbabilityMeasure γ₂] {f : F → ℝ} (hf : Bdd f) :
    lm m γ₁ (fun x => lm m γ₂ fun y => f (x + y)) = lm m (γ₁.conv γ₂) f := by
  have hp {u : F → ℝ} (hu : Bdd u) : ∫ z, u z ∂(γ₁.conv γ₂) = ∫ x, ∫ y, u (x + y) ∂γ₂ ∂γ₁ := by
    rw [Measure.conv, integral_map (by fun_prop) hu.1.aestronglyMeasurable]
    have h2 : Bdd fun p : F × F => u (p.1 + p.2) := ⟨hu.1.comp (by fun_prop), hu.2.imp fun B hB p => hB _⟩
    exact integral_prod _ (h2.int (γ := γ₁.prod γ₂))
  by_cases h0 : m = 0
  · subst h0; simp only [lm, if_true]; exact (hp hf).symm
  · simp only [lm, if_neg h0]
    rw [hp (hf.exp m)]
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h3 : Bdd fun y => f (x + y) := ⟨hf.1.comp (by fun_prop), hf.2.imp fun B hB y => hB _⟩
    simp only
    rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul, Real.exp_log (exp_int_pos h3)]

theorem lm_meas {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω] {γ : Measure Ω} [SFinite γ] {m : ℝ} {u : A → Ω → ℝ}
    (hu : Measurable (Function.uncurry u)) : Measurable fun a => lm m γ (u a) := by
  unfold lm
  split_ifs with h
  · exact (hu.stronglyMeasurable.integral_prod_right (ν := γ)).measurable
  · have h2 : Measurable (Function.uncurry fun a g => Real.exp (m * u a g)) :=
      Real.measurable_exp.comp (measurable_const.mul hu)
    exact measurable_const.mul (Real.measurable_log.comp (h2.stronglyMeasurable.integral_prod_right (ν := γ)).measurable)

theorem chain_meas {A : Type*} [MeasurableSpace A] {f : A → F → ℝ} (hf : Measurable (Function.uncurry f)) :
    ∀ {l : List (ℝ × Measure F)}, Good l → Measurable (Function.uncurry fun a x => chain l (f a) x)
  | [], _ => hf
  | s :: l, hl => by
    have := (hl s List.mem_cons_self).2
    have h1 := chain_meas hf (l := l) fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have h2 : Measurable (Function.uncurry fun (p : A × F) (g : F) => chain l (f p.1) (p.2 + g)) :=
      h1.comp (f := fun q : (A × F) × F => (q.1.1, q.1.2 + q.2)) (by fun_prop)
    exact lm_meas (γ := s.2) (m := s.1) h2
end Pure

variable {L B : ℝ} {f : Ev r → ℝ}

theorem chain_rep {l h : ℝ} (hh : 0 ≤ h) {a : Mt r} (ha : a.PosSemidef) (hf : Tame L B f) (i : ℕ) :
    chain (List.replicate (i + 1) (l, gau (h • a))) f = chain [(l, gau ((((i + 1 : ℕ) : ℝ) * h) • a))] f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.replicate_succ, chain, ih]
    funext x
    simp only [chain]
    have h1 := lm_conv (m := l) (γ₁ := gau (h • a)) (γ₂ := gau ((((i + 1 : ℕ) : ℝ) * h) • a)) (hf.bdd_shift x)
    simp only [← add_assoc] at h1
    rw [h1, gau_conv (ha.smul hh) (ha.smul (by positivity)), ← add_smul]
    congr 3; push_cast; ring

/-- The steps of a schedule. -/
def coarse (lam : ℕ → ℝ) (a : ℕ → Mt r) (m : ℕ) : Steps r := (List.range m).map fun j => (lam j, gau (a j))
/-- One step of the grid with `n` steps in each segment. -/
def fineStep (lam : ℕ → ℝ) (a : ℕ → Mt r) (n k : ℕ) : ℝ × Measure (Ev r) := (lam (k / n), gau ((1 / n : ℝ) • a (k / n)))
/-- The steps of the grid. -/
def fineSteps (lam : ℕ → ℝ) (a : ℕ → Mt r) (n m : ℕ) : Steps r := (List.range (m * n)).map (fineStep lam a n)

theorem coarse_good {lam : ℕ → ℝ} (hl : ∀ j, 0 ≤ lam j) (a : ℕ → Mt r) (m : ℕ) : Good (coarse lam a m) := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨hl j, inferInstance⟩

theorem fine_good {lam : ℕ → ℝ} (hl : ∀ j, 0 ≤ lam j) (a : ℕ → Mt r) (n : ℕ) (s : List ℕ) : Good (s.map (fineStep lam a n)) := by
  intro s hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  exact ⟨hl _, by unfold fineStep; infer_instance⟩

/-- The recursion does not change when segments are divided. -/
theorem chain_fine {lam : ℕ → ℝ} (hl : ∀ j, 0 ≤ lam j) {a : ℕ → Mt r} (ha : ∀ j, (a j).PosSemidef) {n : ℕ} (hn : 0 < n)
    (m : ℕ) : ∀ {f : Ev r → ℝ}, Tame L B f → chain (fineSteps lam a n m) f = chain (coarse lam a m) f := by
  induction m with
  | zero => intro f _; simp [fineSteps, coarse]
  | succ m ih =>
    intro f hf
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have h1 : (List.range n).map (fun i => fineStep lam a n (m * n + i)) = List.replicate n (lam m, gau ((1 / n : ℝ) • a m)) := by
      rw [List.eq_replicate_iff]
      refine ⟨by simp, fun s hs => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
      have : (m * n + i) / n = m := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (List.mem_range.mp hi), add_zero]
      rw [fineStep, this]
    have h2 : fineSteps lam a n (m + 1) = fineSteps lam a n m ++ List.replicate n (lam m, gau ((1 / n : ℝ) • a m)) := by
      rw [fineSteps, Nat.succ_mul, List.range_add, List.map_append, List.map_map, ← h1]; rfl
    have h3 : coarse lam a (m + 1) = coarse lam a m ++ [(lam m, gau (a m))] := by
      rw [coarse, List.range_succ, List.map_append]; rfl
    have h4 := chain_rep (l := lam m) (h := 1 / n) (by positivity) (ha m) hf (n - 1)
    rw [Nat.sub_add_cancel hn, mul_one_div, div_self hn', one_smul] at h4
    have hg : Good [(lam m, gau (a m))] := fun s hs => by
      rw [List.mem_singleton] at hs; subst hs; exact ⟨hl m, inferInstance⟩
    rw [h2, h3, chain_append, chain_append, h4, ih (chain_tame hf hg)]
end Projection.Law
#print axioms Projection.Law.chain_fine
#print axioms Projection.Law.chain_meas
