import Pursuit.Plain
/-! **The Gaussian identity for two replicas.** The direction of the mark is chosen by both replicas and
is orthogonal to the inputs of the first one. The right side has a third replica. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
/-- **The Gibbs average as a third replica.** -/
theorem Energy.av_third {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] (e : Energy φ G)
    {I : Type} [Fintype I] {f : I → Ω → S → S → ℝ} {d : I → Ω → S → S → S → ℝ} (mf : ∀ i, Measurable fun q : Ω × (S × S) => f i q.1 q.2.1 q.2.2)
    (md : ∀ i, Measurable fun q : (Ω × (S × S)) × S => d i q.1.1 q.1.2.1 q.1.2.2 q.2) {C b : ℝ} (C0 : 0 ≤ C) (hf : ∀ i ω z z', |f i ω z z'| ≤ C) (hd : ∀ i ω z z' w, |d i ω z z' w| ≤ b) :
    e.av 2 (fun ω z => ∑ i, f i ω (z 0) (z 1) * (d i ω (z 0) (z 1) (z 0) + d i ω (z 0) (z 1) (z 1) - 2 * ∫ w, d i ω (z 0) (z 1) w ∂e.gibbs ω)) =
      e.av 3 fun ω z => ∑ i, f i ω (z 0) (z 1) * (d i ω (z 0) (z 1) (z 0) + d i ω (z 0) (z 1) (z 1) - 2 * d i ω (z 0) (z 1) (z 2)) := by
  refine integral_congr_ae ?_
  filter_upwards [e.fin] with ω hω
  have pr : IsProbabilityMeasure (e.gibbs ω) := Energy.Fine.prob e hω
  have mr (i : I) {u v w : (Fin 2 → S) × S → S} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) : Measurable fun z => d i ω (u z) (v z) (w z) := by
    have a : Measurable fun z => ((ω, (u z, v z)), w z) := (measurable_const.prodMk (hu.prodMk hv)).prodMk hw
    exact (md i).comp a
  have z0 : Measurable fun z : (Fin 2 → S) × S => z.1 0 := (measurable_pi_apply 0).comp measurable_fst
  have z1 : Measurable fun z : (Fin 2 → S) × S => z.1 1 := (measurable_pi_apply 1).comp measurable_fst
  let K : (Fin 2 → S) × S → ℝ := fun z => ∑ i, f i ω (z.1 0) (z.1 1) * (d i ω (z.1 0) (z.1 1) (z.1 0) + d i ω (z.1 0) (z.1 1) (z.1 1) - 2 * d i ω (z.1 0) (z.1 1) z.2)
  have mFω (i : I) : Measurable fun z : (Fin 2 → S) × S => f i ω (z.1 0) (z.1 1) := (mf i).comp (measurable_const.prodMk (z0.prodMk z1))
  have mK : Measurable K := Finset.measurable_fun_sum _ fun i _ => (mFω i).mul (((mr i z0 z1 z0).add (mr i z0 z1 z1)).sub ((mr i z0 z1 measurable_snd).const_mul 2))
  have bK (z) : |K z| ≤ ∑ _i : I, C * (b + b + 2 * b) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (hf _ _ _ _) ?_ (abs_nonneg _) C0
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hd _ _ _ _ _) (hd _ _ _ _ _))) ?_)
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (hd _ _ _ _ _) zero_le_two
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) (add_draw (e.gibbs ω) (n := 2) mK bK).symm
  simp only [K]
  have ir (i : I) : Integrable (fun w => d i ω (z 0) (z 1) w) (e.gibbs ω) := by
    have m : Measurable fun w : S => d i ω (z 0) (z 1) w := by
      have a : Measurable fun w : S => ((ω, (z 0, z 1)), w) := measurable_const.prodMk measurable_id
      exact (md i).comp a
    exact Integrable.of_bound m.aestronglyMeasurable b (Eventually.of_forall fun w => hd _ _ _ _ _)
  have ii (i : I) : Integrable (fun w => f i ω (z 0) (z 1) * (d i ω (z 0) (z 1) (z 0) + d i ω (z 0) (z 1) (z 1) - 2 * d i ω (z 0) (z 1) w)) (e.gibbs ω) :=
    ((integrable_const _).sub ((ir i).const_mul 2)).const_mul _
  rw [integral_finsetSum _ fun i _ => ii i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub (integrable_const _) ((ir i).const_mul 2), integral_const, probReal_univ, one_smul, integral_const_mul]

namespace Plain
variable {ι : Type} [Fintype ι] {k M : ℕ} {Y U κ : Type} [MeasurableSpace Y] [MeasurableSpace U] [Fintype κ] (P : Plain ι k M Y U κ)
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  {t : I → c.J × U → c.J × U → Coef ι k} (ht : ∀ i, Measurable (Function.uncurry (t i))) {B : ℝ} (B0 : 0 ≤ B) (hB : ∀ i z z' l x, |t i z z' l x| ≤ B)

/-- The direction with the leaf of the first replica. -/
def dart (t : I → c.J × U → c.J × U → Coef ι k) (q : I × ((c.J × U) × (c.J × U))) : c.J × Coef ι k := (q.2.1.1, t q.1 q.2.1 q.2.2)

include ht in
theorem dart_meas : Measurable (dart c t) := measurable_from_prod_countable_right fun i => by
  have : Measurable fun q : (c.J × U) × (c.J × U) => (q.1.1, t i q.1 q.2) := measurable_fst.fst.prodMk (ht i)
  exact this

/-- The derivative of the energy of a replica. -/
def rise (t : I → c.J × U → c.J × U → Coef ι k) (i : I) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z z' w : c.J × U) : ℝ :=
  P.slope ω.1.1 (marks c ω w.1) w.2 (c.dist z.1 w.1) (t i z z')

theorem slope_le {B : ℝ} (B0 : 0 ≤ B) (y : Fin M → Y) (m : Coef ι k) (u : U) (d : ℕ) {v : Coef ι k} (hv : ∀ l x, |v l x| ≤ B) :
    |P.slope y m u d v| ≤ P.E.card * (Fintype.card κ * (P.h.L * P.big B)) + P.big B := by
  have one (i : Fin M) (α : κ) : |P.h.f1 α (y i) (P.inp m u i) * meet d v (P.R i α u)| ≤ P.h.L * P.big B := by
    rw [abs_mul]
    exact mul_le_mul (P.h.f1_le _ _ _) (P.meet_big B0 hv (P.R_le i α u) d) (abs_nonneg _) P.h.L0
  have two (i : Fin M) : |∑ α, P.h.f1 α (y i) (P.inp m u i) * meet d v (P.R i α u)| ≤ Fintype.card κ * (P.h.L * P.big B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => one i α).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (P.meet_big B0 hv (P.Λ_le u) d))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => two i).trans (le_of_eq ?_))
  rw [Finset.sum_const, nsmul_eq_mul]

variable (σ : Measure (Fin M → Y)) [IsProbabilityMeasure σ] (ρ : Measure U) [IsProbabilityMeasure ρ]

/-- The averages of the system. -/
def av (n : ℕ) (Φ : (((Fin M → Y) × (ι → ℝ)) × c.A) → (Fin n → c.J × U) → ℝ) : ℝ := draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy P.H ω)) n Φ

set_option maxHeartbeats 600000 in
include ht B0 hB in
/-- **Gaussian integration by parts.** -/
theorem parts {F : I → (((Fin M → Y) × (ι → ℝ)) × c.A) → c.J × U → c.J × U → ℝ} (mF : ∀ i, Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × U) × (c.J × U)) => F i q.1 q.2.1 q.2.2) {C : ℝ}
    (hF : ∀ i ω z z', |F i ω z z'| ≤ C)
    (inv : ∀ i (ω ω' : ((Fin M → Y) × (ι → ℝ)) × c.A) z z' (ε : ℝ), ω'.1.1 = ω.1.1 → marks c ω' z.1 = (fun l x => marks c ω z.1 l x + ε * t i z z' l x) → F i ω' z z' = F i ω z z') :
    (∀ᵐ ω ∂(σ.prod (gauss ι)).prod c.μ, Integrable (fun z : Fin 2 → c.J × U => ∑ i, F i ω (z 0) (z 1) * pair (t i (z 0) (z 1)) (marks c ω (z 0).1)) (Measure.pi fun _ => (c.base ρ).tilted (c.energy P.H ω))) ∧
    P.av c σ ρ 2 (fun ω z => ∑ i, F i ω (z 0) (z 1) * pair (t i (z 0) (z 1)) (marks c ω (z 0).1)) =
      P.av c σ ρ 3 fun ω z => ∑ i, F i ω (z 0) (z 1) * (P.rise c t i ω (z 0) (z 1) (z 0) + P.rise c t i ω (z 0) (z 1) (z 1) - 2 * P.rise c t i ω (z 0) (z 1) (z 2)) := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne : NeZero (c.base ρ) := Rung.base_ne c
  have nU : Nonempty U := ρ.nonempty_of_neZero
  by_cases hI : Nonempty I
  swap
  · have : IsEmpty I := not_nonempty_iff.mp hI
    simp [av, draws]
  have hτ := dart_meas c ht
  have hB' : ∀ (q : I × ((c.J × U) × (c.J × U))) l x, |(dart c t q).2 l x| ≤ B := fun q => hB _ _ _
  let e := P.energy c hτ B0 hB' hW ρ
  have hc (q : I × ((c.J × U) × (c.J × U))) : (ψ.pull hτ).size q ≤ (k + 1 : ℕ) * (Fintype.card ι * B ^ 2) := by
    change ψ.size (q.2.1.1, t q.1 q.2.1 q.2.2) ≤ _
    rw [hW.size]
    refine (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun x _ => (sq_le_sq' (abs_le.mp (hB q.1 q.2.1 q.2.2 l x)).1 (abs_le.mp (hB q.1 q.2.1 q.2.2 l x)).2)).trans (le_of_eq ?_)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have p2 : Measurable fun p : (((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin 2 → c.J × U) => (p.1, (p.2 0, p.2 1)) :=
    measurable_fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd))
  have q2 (i : I) : Measurable fun z : Fin 2 → c.J × U => (i, (z 0, z 1)) := measurable_const.prodMk ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have C0 : 0 ≤ C := by
    obtain ⟨i⟩ := hI
    obtain ⟨ω⟩ := ((σ.prod (gauss ι)).prod c.μ).nonempty_of_neZero
    obtain ⟨z⟩ : Nonempty (c.J × U) := inferInstance
    exact (abs_nonneg _).trans (hF i ω z z)
  have dd (j : c.J) : c.dist j j = k := sched_diag c.shape j
  have part (i : I) := e.replica_parts (n := 2) (t := fun z => (i, (z 0, z 1))) hc (q2 i) (F := fun p => F i p.1 (p.2 0) (p.2 1)) (F' := fun _ => 0) (B := C) (L := 0) ((mF i).comp p2) measurable_const (fun p => hF _ _ _ _)
    (fun p ε ε' _ _ => by
      have a (ε : ℝ) : F i ((ψ.pull hτ).act (fun z : Fin 2 → c.J × U => (i, (z 0, z 1))) ε p).1 (p.2 0) (p.2 1) = F i p.1 (p.2 0) (p.2 1) := by
        refine inv i _ _ _ _ ε (hW.fst _ _ _) ?_
        change marks c (ψ.move ε ((p.2 0).1, t i (p.2 0) (p.2 1)) p.1) (p.2 0).1 = _
        rw [marks_move c hW]
        funext l x
        rw [dd, if_pos (Nat.lt_succ_iff.mp l.2)]
      change |F i ((ψ.pull hτ).act (fun z : Fin 2 → c.J × U => (i, (z 0, z 1))) ε p).1 (p.2 0) (p.2 1) - F i ((ψ.pull hτ).act (fun z : Fin 2 → c.J × U => (i, (z 0, z 1))) ε' p).1 (p.2 0) (p.2 1)| ≤ _
      rw [a, a, sub_self, abs_zero, zero_mul])
    fun p => by
      have a (ε : ℝ) : F i ((ψ.pull hτ).act (fun z : Fin 2 → c.J × U => (i, (z 0, z 1))) ε p).1 (p.2 0) (p.2 1) = F i p.1 (p.2 0) (p.2 1) := by
        refine inv i _ _ _ _ ε (hW.fst _ _ _) ?_
        change marks c (ψ.move ε ((p.2 0).1, t i (p.2 0) (p.2 1)) p.1) (p.2 0).1 = _
        rw [marks_move c hW]
        funext l x
        rw [dd, if_pos (Nat.lt_succ_iff.mp l.2)]
      exact (hasDerivAt_const (0:ℝ) (F i p.1 (p.2 0) (p.2 1))).congr_of_eventuallyEq (Eventually.of_forall fun ε => a ε)
  have gg (i : I) (p : (((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin 2 → c.J × U)) : (ψ.pull hτ).g p.1 (i, (p.2 0, p.2 1)) = pair (t i (p.2 0) (p.2 1)) (marks c p.1 (p.2 0).1) := hW.g _ _ _
  have i1 : Integrable (fun p : (((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin 2 → c.J × U) => e.W 2 p * ∑ i, F i p.1 (p.2 0) (p.2 1) * pair (t i (p.2 0) (p.2 1)) (marks c p.1 (p.2 0).1)) (Energy.ref (ψ.pull hτ) (c.base ρ) 2) := by
    have := integrable_finsetSum Finset.univ fun i _ => (part i).1
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [gg, Finset.mul_sum]
  have i2 : Integrable (fun p : (((Fin M → Y) × (ι → ℝ)) × c.A) × (Fin 2 → c.J × U) => e.W 2 p * ∑ i, F i p.1 (p.2 0) (p.2 1) * (P.rise c t i p.1 (p.2 0) (p.2 1) (p.2 0) + P.rise c t i p.1 (p.2 0) (p.2 1) (p.2 1) - 2 * e.J (p.1, (i, (p.2 0, p.2 1)))))
      (Energy.ref (ψ.pull hτ) (c.base ρ) 2) := by
    have := integrable_finsetSum Finset.univ fun i _ => (part i).2.1
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Finset.mul_sum, Fin.sum_univ_two, zero_add]
    rfl
  have law : (ψ.pull hτ).P = (σ.prod (gauss ι)).prod c.μ := hW.law
  have eq : ∫ p, e.W 2 p * ∑ i, F i p.1 (p.2 0) (p.2 1) * pair (t i (p.2 0) (p.2 1)) (marks c p.1 (p.2 0).1) ∂Energy.ref (ψ.pull hτ) (c.base ρ) 2 =
      ∫ p, e.W 2 p * ∑ i, F i p.1 (p.2 0) (p.2 1) * (P.rise c t i p.1 (p.2 0) (p.2 1) (p.2 0) + P.rise c t i p.1 (p.2 0) (p.2 1) (p.2 1) - 2 * e.J (p.1, (i, (p.2 0, p.2 1)))) ∂Energy.ref (ψ.pull hτ) (c.base ρ) 2 := by
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => ?_, integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have := (part i).2.2
      simp only [gg, Fin.sum_univ_two, zero_add] at this
      exact this
    · refine (part i).2.1.congr (Eventually.of_forall fun p => ?_)
      simp only [Fin.sum_univ_two, zero_add]
      rfl
    · refine (part i).1.congr (Eventually.of_forall fun p => ?_)
      simp only [gg]
  refine ⟨?_, ?_⟩
  · have a := i1.prod_right_ae
    rw [← law]
    filter_upwards [a, e.fin] with ω h1 h2
    have h3 := Energy.Fine.pi (n := 2) e h2
    change Integrable _ (Measure.pi fun _ : Fin 2 => e.gibbs ω)
    have mw : Measurable fun z : Fin 2 → c.J × U => ENNReal.ofReal (e.W 2 (ω, z)) := (e.W_meas.comp measurable_prodMk_left).ennreal_ofReal
    rw [← h3, integrable_withDensity_iff_integrable_smul' mw (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine h1.congr (Eventually.of_forall fun z => ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (e.W_nonneg _)]
  · have a1 := e.av_eq (Φ := fun ω z => ∑ i, F i ω (z 0) (z 1) * pair (t i (z 0) (z 1)) (marks c ω (z 0).1)) i1
    have a2 := e.av_eq (Φ := fun ω z => ∑ i, F i ω (z 0) (z 1) * (P.rise c t i ω (z 0) (z 1) (z 0) + P.rise c t i ω (z 0) (z 1) (z 1) - 2 * e.J (ω, (i, (z 0, z 1))))) i2
    have a3 := a1.symm.trans (eq.trans a2)
    have l1 := P.energy_av c hτ B0 hB' hW ρ 2 fun ω z => ∑ i, F i ω (z 0) (z 1) * pair (t i (z 0) (z 1)) (marks c ω (z 0).1)
    have l3 := P.energy_av c hτ B0 hB' hW ρ 3 fun ω z => ∑ i, F i ω (z 0) (z 1) * (P.rise c t i ω (z 0) (z 1) (z 0) + P.rise c t i ω (z 0) (z 1) (z 1) - 2 * P.rise c t i ω (z 0) (z 1) (z 2))
    have jj (i : I) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z z' : c.J × U) : e.J (ω, (i, (z, z'))) = ∫ w, P.rise c t i ω z z' w ∂e.gibbs ω := rfl
    have md (i : I) : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × U) × (c.J × U))) × (c.J × U) => P.rise c t i q.1.1 q.1.2.1 q.1.2.2 q.2 := by
      have a : Measurable fun q : ((((Fin M → Y) × (ι → ℝ)) × c.A) × ((c.J × U) × (c.J × U))) × (c.J × U) => ((q.1.1, (i, q.1.2)), q.2) :=
        (measurable_fst.fst.prodMk (measurable_const.prodMk measurable_fst.snd)).prodMk measurable_snd
      have b := (P.slope_at c hτ).comp a
      exact b
    have bd (i : I) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z z' w : c.J × U) : |P.rise c t i ω z z' w| ≤ P.E.card * (Fintype.card κ * (P.h.L * P.big B)) + P.big B := P.slope_le B0 _ _ _ _ (hB i z z')
    have a4 := e.av_third (f := F) (d := P.rise c t) mF md C0 hF bd
    simp only [jj] at a3
    exact l1.symm.trans (a3.trans (a4.trans l3))
end Plain
end Projection.Gibbs
#print axioms Projection.Gibbs.Plain.parts
