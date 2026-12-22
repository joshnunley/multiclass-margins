import Pursuit.Skew
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Gaussian.Real
/-! Gaussian fields built from one standard Gaussian: finite vectors, products, spectators, and
independent copies in infinite number. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {Ω Ω' T T' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace T] [MeasurableSpace T']

/-- The density of a shift passes through a map that commutes with the shift. -/
theorem push_shift {P : Measure Ω} {u : Ω → Ω'} (hu : Measurable u) {m : Ω → Ω} {m' : Ω' → Ω'} (hm : Measurable m) (hm' : Measurable m')
    {D : Ω' → ℝ≥0∞} (hD : Measurable D) (comm : ∀ ω, u (m ω) = m' (u ω)) (h : P.map m = P.withDensity fun ω => D (u ω)) :
    (P.map u).map m' = (P.map u).withDensity D := by
  rw [Measure.map_map hm' hu, show m' ∘ u = u ∘ m from funext fun ω => (comm ω).symm, ← Measure.map_map hu hm, h]
  ext s hs
  rw [Measure.map_apply hu hs, withDensity_apply _ (hu hs), withDensity_apply _ hs, setLIntegral_map hs hD hu]

namespace Field

theorem dens_at (φ : Field Ω T) (ε : ℝ) (t : T) : Measurable fun ω => ENNReal.ofReal (Real.exp (ε * φ.g ω t - ε ^ 2 * φ.size t / 2)) :=
  (((φ.meas.comp measurable_prodMk_right).const_mul ε).sub_const _).exp.ennreal_ofReal

theorem move_at (φ : Field Ω T) (ε : ℝ) (t : T) : Measurable (φ.move ε t) := (φ.move_meas ε).comp measurable_prodMk_left

theorem move_comp (φ : Field Ω T) (ε : ℝ) {X : Type} [MeasurableSpace X] {a : X → T} {b : X → Ω} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => φ.move ε (a x) (b x) := (φ.move_meas ε).comp (ha.prodMk hb)

theorem g_comp (φ : Field Ω T) {X : Type} [MeasurableSpace X] {a : X → T} {b : X → Ω} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => φ.g (b x) (a x) := φ.meas.comp (hb.prodMk ha)

/-- The same field with its directions chosen by a map. -/
def pull (φ : Field Ω T) {τ : T' → T} (hτ : Measurable τ) : Field Ω T' where
  P := φ.P
  prob := φ.prob
  g ω t := φ.g ω (τ t)
  meas := φ.meas.comp (measurable_fst.prodMk (hτ.comp measurable_snd))
  size t := φ.size (τ t)
  size_meas := φ.size_meas.comp hτ
  size_nonneg _ := φ.size_nonneg _
  move ε t := φ.move ε (τ t)
  still _ := φ.still _
  move_meas ε := (φ.move_meas ε).comp ((hτ.comp measurable_fst).prodMk measurable_snd)
  shift ε _ := φ.shift ε _

/-- The zero field over any randomness. -/
def zero (P : Measure Ω) [IsProbabilityMeasure P] (T : Type) [MeasurableSpace T] : Field Ω T where
  P := P
  g _ _ := 0
  meas := measurable_const
  size _ := 0
  size_meas := measurable_const
  size_nonneg _ := le_rfl
  move _ _ ω := ω
  still _ _ := rfl
  move_meas _ := measurable_snd
  shift _ _ := by simp [Measure.map_id']

/-- The sum of independent fields, each with its own direction. -/
def prod (φ : Field Ω T) (ψ : Field Ω' T') : Field (Ω × Ω') (T × T') where
  P := φ.P.prod ψ.P
  g ω t := φ.g ω.1 t.1 + ψ.g ω.2 t.2
  meas := (φ.meas.comp (measurable_fst.fst.prodMk measurable_snd.fst)).add (ψ.meas.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  size t := φ.size t.1 + ψ.size t.2
  size_meas := (φ.size_meas.comp measurable_fst).add (ψ.size_meas.comp measurable_snd)
  size_nonneg _ := add_nonneg (φ.size_nonneg _) (ψ.size_nonneg _)
  move ε t ω := (φ.move ε t.1 ω.1, ψ.move ε t.2 ω.2)
  still _ _ := Prod.ext (φ.still _ _) (ψ.still _ _)
  move_meas ε := ((φ.move_meas ε).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((ψ.move_meas ε).comp (measurable_fst.snd.prodMk measurable_snd.snd))
  shift ε t := by
    have h := Measure.map_prod_map φ.P ψ.P (φ.move_at ε t.1) (ψ.move_at ε t.2)
    rw [φ.shift, ψ.shift, prod_withDensity (φ.dens_at ε t.1) (ψ.dens_at ε t.2)] at h
    refine h.symm.trans (congrArg _ (funext fun ω => ?_))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

/-- One standard Gaussian variable. -/
def one : Field ℝ ℝ where
  P := gaussianReal 0 1
  g ω t := t * ω
  meas := measurable_snd.mul measurable_fst
  size t := t ^ 2
  size_meas := measurable_id.pow_const 2
  size_nonneg := sq_nonneg
  move ε t ω := ω + ε * t
  still t ω := by ring
  move_meas ε := measurable_snd.add (measurable_fst.const_mul ε)
  shift ε t := by
    rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by fun_prop)]
    refine congrArg _ (funext fun x => ?_)
    rw [Pi.mul_apply, gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal, gaussianPDFReal,
      mul_assoc (√(2 * Real.pi * _))⁻¹, ← Real.exp_add]
    congr 3
    simp only [NNReal.coe_one]; ring

/-- Finitely many independent copies, all moved at the same time. -/
def pi (κ : Type) [Fintype κ] (φ : Field Ω T) : Field (κ → Ω) (κ → T) where
  P := Measure.pi fun _ => φ.P
  g ω t := ∑ k, φ.g (ω k) (t k)
  meas := Finset.measurable_fun_sum _ fun k _ => φ.g_comp ((measurable_pi_apply k).comp measurable_snd) ((measurable_pi_apply k).comp measurable_fst)
  size t := ∑ k, φ.size (t k)
  size_meas := Finset.measurable_fun_sum _ fun k _ => φ.size_meas.comp (measurable_pi_apply k)
  size_nonneg _ := Finset.sum_nonneg fun _ _ => φ.size_nonneg _
  move ε t ω k := φ.move ε (t k) (ω k)
  still _ _ := funext fun _ => φ.still _ _
  move_meas ε := measurable_pi_lambda _ fun k => φ.move_comp ε ((measurable_pi_apply k).comp measurable_fst) ((measurable_pi_apply k).comp measurable_snd)
  shift ε t := by
    have pr (k : κ) : IsProbabilityMeasure (φ.P.map (φ.move ε (t k))) := Measure.isProbabilityMeasure_map (φ.move_at ε (t k)).aemeasurable
    have q := Measure.pi_map_pi (μ := fun _ : κ => φ.P) (f := fun k => φ.move ε (t k)) fun k => (φ.move_at ε (t k)).aemeasurable
    refine Eq.trans q ?_
    refine Measure.pi_eq fun s hs => ?_
    have e (ω : κ → Ω) : (univ.pi s).indicator (fun ω => ENNReal.ofReal (Real.exp (ε * ∑ k, φ.g (ω k) (t k) - ε ^ 2 * (∑ k, φ.size (t k)) / 2))) ω =
        ∏ k, (s k).indicator (fun x => ENNReal.ofReal (Real.exp (ε * φ.g x (t k) - ε ^ 2 * φ.size (t k) / 2))) (ω k) := by
      by_cases h : ω ∈ univ.pi s
      · rw [indicator_of_mem h, Finset.prod_congr rfl fun k _ => indicator_of_mem (h k (mem_univ k)) _,
          ← ENNReal.ofReal_prod_of_nonneg fun k _ => (Real.exp_pos _).le, ← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
          ← Finset.sum_div, ← Finset.mul_sum]
      · rw [indicator_of_notMem h]
        obtain ⟨k, hk⟩ : ∃ k, ω k ∉ s k := by simpa [mem_univ_pi] using h
        exact (Finset.prod_eq_zero (Finset.mem_univ k) (indicator_of_notMem hk _)).symm
    have m (k : κ) : Measurable ((s k).indicator fun x => ENNReal.ofReal (Real.exp (ε * φ.g x (t k) - ε ^ 2 * φ.size (t k) / 2))) :=
      (φ.dens_at ε (t k)).indicator (hs k)
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs), lintegral_congr e,
      lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ (iIndepFun_pi fun k => (m k).aemeasurable) fun k => (m k).comp (measurable_pi_apply k)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [φ.shift, withDensity_apply _ (hs k), ← lintegral_indicator (hs k)]
    exact (measurePreserving_eval (fun _ : κ => φ.P) k).lintegral_comp (m k)

section many
variable {κ : Type} [DecidableEq κ]

theorem update_meas (i : κ) {X : Type} [MeasurableSpace X] {a : X → κ → Ω} {b : X → Ω} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => Function.update (a x) i (b x) := by
  refine measurable_pi_lambda _ fun j => ?_
  by_cases h : j = i
  · subst h
    simp_rw [Function.update_self]
    exact hb
  · simp_rw [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp ha

/-- Replacing one coordinate by an independent copy keeps the product law. -/
theorem replace (P : Measure Ω) [IsProbabilityMeasure P] (i : κ) :
    MeasurePreserving (fun p : Ω × (κ → Ω) => Function.update p.2 i p.1) (P.prod (Measure.infinitePi fun _ => P)) (Measure.infinitePi fun _ => P) := by
  have m : Measurable fun p : Ω × (κ → Ω) => Function.update p.2 i p.1 := update_meas i measurable_snd measurable_fst
  refine ⟨m, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [Measure.map_apply m (.pi s.countable_toSet fun _ _ => ht _)]
  by_cases hi : i ∈ s
  · have e : (fun p : Ω × (κ → Ω) => Function.update p.2 i p.1) ⁻¹' (s : Set κ).pi t = t i ×ˢ ((s.erase i : Finset κ) : Set κ).pi t := by
      ext p
      rw [mem_preimage, Set.mem_pi, mem_prod, Set.mem_pi]
      constructor
      · refine fun h => ⟨by simpa using h i hi, fun j hj => ?_⟩
        have hj' := Finset.mem_erase.mp (Finset.mem_coe.mp hj)
        simpa [Function.update_of_ne hj'.1] using h j hj'.2
      · rintro ⟨h1, h2⟩ j hj
        by_cases h : j = i
        · subst h; simpa using h1
        · simpa [Function.update_of_ne h] using h2 j (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h, hj⟩))
    rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j, Finset.mul_prod_erase s (fun j => P (t j)) hi]
  · have e : (fun p : Ω × (κ → Ω) => Function.update p.2 i p.1) ⁻¹' (s : Set κ).pi t = univ ×ˢ (s : Set κ).pi t := by
      ext p
      rw [mem_preimage, Set.mem_pi, mem_prod, Set.mem_pi, and_iff_right (mem_univ _)]
      refine forall₂_congr fun j hj => ?_
      have hj' : j ≠ i := fun h => hi (h ▸ Finset.mem_coe.mp hj)
      rw [Function.update_of_ne hj']
    rw [e, Measure.prod_prod, measure_univ, one_mul, Measure.infinitePi_pi _ fun j _ => ht j]

/-- Any number of independent copies. A direction names one copy and a direction there. -/
def many (κ : Type) [DecidableEq κ] [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (φ : Field Ω T) : Field (κ → Ω) (κ × T) where
  P := Measure.infinitePi fun _ => φ.P
  g ω t := φ.g (ω t.1) t.2
  meas := by
    have h : Measurable fun q : κ × ((κ → Ω) × T) => φ.g (q.2.1 q.1) q.2.2 :=
      measurable_from_prod_countable_right fun k => φ.g_comp measurable_snd ((measurable_pi_apply k).comp measurable_fst)
    exact h.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  size t := φ.size t.2
  size_meas := φ.size_meas.comp measurable_snd
  size_nonneg _ := φ.size_nonneg _
  move ε t ω := Function.update ω t.1 (φ.move ε t.2 (ω t.1))
  still t ω := by rw [φ.still, Function.update_eq_self]
  move_meas ε := by
    have h : Measurable fun q : κ × (T × (κ → Ω)) => Function.update q.2.2 q.1 (φ.move ε q.2.1 (q.2.2 q.1)) := by
      exact measurable_from_prod_countable_right fun k => update_meas k measurable_snd (φ.move_comp ε measurable_fst ((measurable_pi_apply k).comp measurable_snd))
    exact h.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  shift ε t := by
    obtain ⟨i, t⟩ := t
    simp only
    set Q : Measure (κ → Ω) := Measure.infinitePi fun _ => φ.P with hQ
    have r := replace φ.P i
    have mv := φ.move_at ε t
    have m' : Measurable fun ω : κ → Ω => Function.update ω i (φ.move ε t (ω i)) := update_meas i measurable_id (mv.comp (measurable_pi_apply i))
    have h := push_shift (P := φ.P.prod Q) r.measurable (m := fun p => (φ.move ε t p.1, p.2)) (m' := fun ω : κ → Ω => Function.update ω i (φ.move ε t (ω i)))
      ((mv.comp measurable_fst).prodMk measurable_snd) m' (D := fun ω => ENNReal.ofReal (Real.exp (ε * φ.g (ω i) t - ε ^ 2 * φ.size t / 2)))
      ((φ.dens_at ε t).comp (measurable_pi_apply i)) (fun p => by simp) ?_
    · rwa [r.map_eq] at h
    · have a := Measure.map_prod_map φ.P Q mv measurable_id
      rw [φ.shift, Measure.map_id, prod_withDensity_left (φ.dens_at ε t)] at a
      refine a.symm.trans (congrArg _ (funext fun p => ?_))
      simp
end many

/-- Transport along a measurable equivalence. -/
def carry (φ : Field Ω T) (e : Ω ≃ᵐ Ω') : Field Ω' T where
  P := φ.P.map e
  prob := Measure.isProbabilityMeasure_map e.measurable.aemeasurable
  g ω t := φ.g (e.symm ω) t
  meas := φ.meas.comp ((e.symm.measurable.comp measurable_fst).prodMk measurable_snd)
  size := φ.size
  size_meas := φ.size_meas
  size_nonneg := φ.size_nonneg
  move ε t ω := e (φ.move ε t (e.symm ω))
  still t ω := by rw [φ.still, e.apply_symm_apply]
  move_meas ε := e.measurable.comp ((φ.move_meas ε).comp (measurable_fst.prodMk (e.symm.measurable.comp measurable_snd)))
  shift ε t := by
    refine push_shift e.measurable (φ.move_at ε t) (e.measurable.comp ((φ.move_at ε t).comp e.symm.measurable))
      (((φ.dens_at ε t)).comp e.symm.measurable) (fun ω => by simp) ?_
    rw [φ.shift]
    refine congrArg _ (funext fun ω => ?_)
    simp
end Field
end Projection.Gibbs
#print axioms Projection.Gibbs.Field.pi
#print axioms Projection.Gibbs.Field.many
#print axioms Projection.Gibbs.Field.carry
#print axioms Projection.Gibbs.Field.one
