import Balance
import Access.Marks
import Access.Decompose
import Access.Normal
import Pursuit.Plans
/-! The inputs of the published prediction problem carry a process with Gaussian increments, a
label and a seed. Controls of one process can be copied to any other one. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r N : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {b : ℕ → Mt r} {ρ : Measure Θ}
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Walk N b ρ μ)
  {Ω' : Type*} [mΩ' : MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] (Y' : Walk N b ρ μ')

theorem Walk.build_all {w : ℕ → Ω → Ev r} (hw : ∀ k ≤ N, Measurable[Y.G k] (w k)) : Measurable (Y.build N (N + 1) w) :=
  (Y.build_meas le_rfl le_rfl fun j hj => (hw j (Nat.lt_succ_iff.mp hj)).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl).mono (Y.le _) le_rfl

/-- Records of predictable controls are plans. -/
theorem Walk.plan_of {w : ℕ → Ω → Ev r} (hw : ∀ k ≤ N, Measurable[Y.G k] (w k)) : Plan b ρ (μ.map (Y.build N (N + 1) w)) := by
  have hbk {p k : ℕ} (hp : p ≤ k) (hk : k ≤ N) : Measurable[Y.G k] (Y.build p (k + 1) w) :=
    Y.build_meas hp hk fun j hj => (hw j (by omega)).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl
  have hbm := Y.build_all hw
  have hcut {k : ℕ} (ω : Ω) : cut k (k + 1) (Y.build N (N + 1) w ω) = Y.build k (k + 1) w ω := by
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · show (if (i:ℕ) < k then (if (i:ℕ) < N then Y.g i ω else 0) else 0) = if (i:ℕ) < k then Y.g i ω else 0
      rw [if_pos i.2]
    · show (if (i:ℕ) < k + 1 then (if (i:ℕ) < N + 1 then w i ω else 0) else 0) = if (i:ℕ) < k + 1 then w i ω else 0
      rw [if_pos i.2]
  have hnz {k : ℕ} (hk : k < N) (ω : Ω) : nz k (Y.build N (N + 1) w ω) = Y.g k ω := by rw [nz, dif_pos hk]; exact if_pos hk
  refine ⟨Measure.isProbabilityMeasure_map hbm.aemeasurable, ?_, fun k hk => ?_⟩
  · rw [Measure.map_map measurable_fst hbm]; exact Y.mark_law
  · rw [Measure.map_map ((cut_cont k (k + 1)).measurable.prodMk (nz_cont k).measurable) hbm,
      Measure.map_map (cut_cont k (k + 1)).measurable hbm]
    have e1 : (fun z => (cut k (k + 1) z, nz k z)) ∘ Y.build N (N + 1) w = fun ω => (Y.build k (k + 1) w ω, Y.g k ω) := by
      funext ω; exact Prod.ext (hcut ω) (hnz hk ω)
    have e2 : cut k (k + 1) ∘ Y.build N (N + 1) w = Y.build k (k + 1) w := funext hcut
    rw [e1, e2, ← Y.g_law k hk]
    exact law_prod (Y.le k) (hbk le_rfl hk.le) ((Y.g_meas k hk).mono (Y.le _) le_rfl) (Y.g_indep k hk)

/-- **Controls can be copied to another process.** -/
theorem Walk.recast {w : ℕ → Ω → Ev r} (hw : ∀ k ≤ N, Measurable[Y.G k] (w k)) : ∃ w' : ℕ → Ω' → Ev r,
    (∀ k ≤ N, Measurable[Y'.G k] (w' k)) ∧ μ'.map (Y'.build N (N + 1) w') = μ.map (Y.build N (N + 1) w) :=
  Y'.simulate (Y.plan_of hw)

theorem Walk.build_ct (w : ℕ → Ω → Ev r) {k : ℕ} (hk : k ≤ N) (ω : Ω) : ct k (Y.build N (N + 1) w ω) = w k ω := by
  rw [ct, dif_pos (Nat.lt_succ_of_le hk)]; exact if_pos (Nat.lt_succ_of_le hk)
end Projection.Law

namespace Multi
open Projection.Law
open Access (Input inputs before gauss)
variable {r : ℕ}
local notation "𝕌" => unitInterval

theorem both_exists (r : ℕ) : ∃ s : 𝕌 → Ev (r + 1) × 𝕌, Measurable s ∧ (volume : Measure 𝕌).map s = (coin r).prod volume :=
  Measure.exists_measurable_map_eq _
/-- A mark and an independent seed from one uniform seed. -/
def both (r : ℕ) : 𝕌 → Ev (r + 1) × 𝕌 := (both_exists r).choose
theorem both_meas : Measurable (both r) := (both_exists r).choose_spec.1
theorem both_law : (volume : Measure 𝕌).map (both r) = (coin r).prod volume := (both_exists r).choose_spec.2

/-- The label carried by a seed. -/
def tint (x : 𝕌) : Fin (r + 1) := lab (both r x).1
theorem tint_meas : Measurable (tint (r := r)) := lab_meas.comp (measurable_fst.comp both_meas)

section Inputs
variable {J M : ℕ} {S b : ℕ → Mt r} {σ : ℝ}

theorem inputs_fst : (inputs J S).map Prod.fst = (volume : Measure 𝕌) := by
  rw [inputs, Measure.map_fst_prod, measure_univ, one_smul]

theorem inputs_inc (k : Fin J) : (inputs J S).map (fun p => p.2 k) = gauss (S (k + 1) - S k) := by
  have e : (fun p : Input r J => p.2 k) = (fun x : Fin J → Fin r → ℝ => x k) ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply k) measurable_snd, inputs, Measure.map_snd_prod, measure_univ, one_smul]
  exact (measurePreserving_eval (fun j : Fin J => gauss (S (j + 1) - S j)) k).map_eq

/-- An increment is independent of the seed and the earlier ones. -/
theorem inputs_indep (k : Fin J) : IndepFun (fun p : Input r J => p.2 k)
    (fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < k.1} => p.2 i)) (inputs J S) := by
  let π : Measure (Fin J → Fin r → ℝ) := Measure.pi fun j : Fin J => gauss (S (j + 1) - S j)
  have hπ : iIndepFun (fun (i : Fin J) (x : Fin J → Fin r → ℝ) => x i) π :=
    iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
  have h2 : IndepFun (fun x : Fin J → Fin r → ℝ => x k) (fun x (i : {i : Fin J // i.1 < k.1}) => x i) π := by
    have h := hπ.indepFun_finset {k} (Finset.univ.filter fun i : Fin J => i.1 < k.1) (by simp) (fun i => measurable_pi_apply i)
    have m1 : Measurable fun x : ({k} : Finset (Fin J)) → Fin r → ℝ => x ⟨k, Finset.mem_singleton_self k⟩ := by fun_prop
    have m2 : Measurable fun (x : (Finset.univ.filter fun i : Fin J => i.1 < k.1 : Finset (Fin J)) → Fin r → ℝ) (i : {i : Fin J // i.1 < k.1}) =>
        x ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩ := by fun_prop
    exact h.comp m1 m2
  have hrm : Measurable fun x : Fin J → Fin r → ℝ => fun i : {i : Fin J // i.1 < k.1} => x i :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply _
  have hm1 : Measurable fun p : Input r J => p.2 k := (measurable_pi_apply k).comp measurable_snd
  have hm2 : Measurable fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < k.1} => p.2 i) :=
    measurable_fst.prodMk (hrm.comp measurable_snd)
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have h3 (a : 𝕌) : MeasurableSet (Prod.mk a ⁻¹' t) := measurable_prodMk_left ht
  have e1 : inputs J S = (volume : Measure 𝕌).prod π := rfl
  have e2 (a : 𝕌) : π (Prod.mk a ⁻¹' ((fun p : Input r J => p.2 k) ⁻¹' s ∩ (fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < k.1} => p.2 i)) ⁻¹' t)) =
      π ((fun x => x k) ⁻¹' s) * π ((fun x (i : {i : Fin J // i.1 < k.1}) => x i) ⁻¹' (Prod.mk a ⁻¹' t)) :=
    h2.measure_inter_preimage_eq_mul s _ hs (h3 a)
  have e3 : ((volume : Measure 𝕌).prod π) ((fun p : Input r J => p.2 k) ⁻¹' s) = π ((fun x => x k) ⁻¹' s) := by
    rw [Measure.prod_apply (hm1 hs)]
    have : ∀ a : 𝕌, π (Prod.mk a ⁻¹' ((fun p : Input r J => p.2 k) ⁻¹' s)) = π ((fun x => x k) ⁻¹' s) := fun a => rfl
    simp_rw [this]; simp
  rw [e1, e3, Measure.prod_apply ((hm1 hs).inter (hm2 ht)), Measure.prod_apply (hm2 ht)]
  simp_rw [e2]
  rw [lintegral_const_mul]
  · rfl
  · exact measurable_measure_prodMk_left (ν := π) (hm2 ht)

theorem toLp_meas : Measurable fun x : Fin r → ℝ => (toLp 2 x : Ev r) := (PiLp.continuous_toLp 2 _).measurable

theorem scale_meas (σ : ℝ) : Measurable fun x : Fin r → ℝ => (σ • toLp 2 x : Ev r) := toLp_meas.const_smul σ

theorem past_meas (j : ℕ) : Measurable[before r J j] fun p : Input r J => (p.1, fun i : {i : Fin J // i.1 < j} => p.2 i) :=
  comap_measurable _

theorem inc_meas {k : ℕ} (h : k < J) : Measurable[before r J (k + 1)] fun p : Input r J => p.2 ⟨k, h⟩ := by
  exact (measurable_pi_apply (⟨⟨k, h⟩, Nat.lt_succ_self k⟩ : {i : Fin J // i.1 < k + 1})).comp (measurable_snd.comp (past_meas (k + 1)))

theorem seed_known (j : ℕ) : Measurable[before r J j] fun p : Input r J => p.1 :=
  Measurable.comp (g := fun q : 𝕌 × ({i : Fin J // i.1 < j} → Fin r → ℝ) => q.1) measurable_fst (past_meas j)

/-- The process carried by the inputs. -/
def inWalk (hσ : 0 < σ) (hJ : M ≤ J) (hb : ∀ k < M, S (k + 1) - S k = σ ^ 2 • b k) (hp : ∀ k < M, (b k).PosSemidef) :
    Walk M b (coin r) (inputs J S) where
  G := before r J
  mono := Access.before_mono r J
  le := Access.before_le r J
  g k p := if h : k < J then σ⁻¹ • toLp 2 (p.2 ⟨k, h⟩) else 0
  g_meas k hk := by
    have h : k < J := by omega
    simp only [dif_pos h]
    exact (scale_meas σ⁻¹).comp (inc_meas h)
  g_law k hk := by
    have h : k < J := by omega
    have hT : (σ⁻¹ • (1 : Mt r)).IsHermitian := by simp [Matrix.IsHermitian]
    have e : (fun p : Input r J => if h : k < J then σ⁻¹ • toLp 2 (p.2 ⟨k, h⟩) else 0) =
        (fun x : Fin r → ℝ => (σ⁻¹ • toLp 2 x : Ev r)) ∘ fun p => p.2 ⟨k, h⟩ := by funext p; exact dif_pos h
    have e2 : (fun x : Fin r → ℝ => (σ⁻¹ • toLp 2 x : Ev r)) ∘ ofLp = act (σ⁻¹ • (1 : Mt r)) := by
      funext x
      rw [act, map_smul, map_one]; rfl
    rw [e, ← Measure.map_map (scale_meas σ⁻¹) ((measurable_pi_apply _).comp measurable_snd), inputs_inc, gauss,
      Measure.map_map (scale_meas σ⁻¹) (PiLp.continuous_ofLp 2 _).measurable, e2]
    show (gau (S (k + 1) - S k)).map _ = _
    rw [hb k hk, gau_map ((hp k hk).smul (sq_nonneg σ)) hT]
    congr 1
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, smul_smul]
    have : σ⁻¹ * σ⁻¹ * σ ^ 2 = 1 := by field_simp
    rw [this, one_smul]
  g_indep k hk := by
    have h : k < J := by omega
    have h1 := (IndepFun_iff_Indep _ _ _).mp (inputs_indep (S := S) (⟨k, h⟩ : Fin J))
    refine indep_of_indep_of_le_left h1 ?_
    simp only [dif_pos h]
    exact ((scale_meas σ⁻¹).comp (comap_measurable fun p : Input r J => p.2 ⟨k, h⟩)).comap_le
  mark p := (both r p.1).1
  seed p := (both r p.1).2
  mark_meas := (measurable_fst.comp both_meas).comp (seed_known 0)
  mark_law := by
    have e : (fun p : Input r J => (both r p.1).1) = (Prod.fst ∘ both r) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_fst.comp both_meas) measurable_fst, inputs_fst, ← Measure.map_map measurable_fst both_meas,
      both_law, Measure.map_fst_prod, measure_univ, one_smul]
  seed_meas := (measurable_snd.comp both_meas).comp (seed_known 0)
  seed_law := by
    have e : (fun p : Input r J => (both r p.1).2) = (Prod.snd ∘ both r) ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map (measurable_snd.comp both_meas) measurable_fst, inputs_fst, ← Measure.map_map measurable_snd both_meas,
      both_law, Measure.map_snd_prod, measure_univ, one_smul]
  seed_indep := by
    have h1 : Measurable fun p : Input r J => (both r p.1).1 := (measurable_fst.comp both_meas).comp measurable_fst
    have h2 : Measurable fun p : Input r J => (both r p.1).2 := (measurable_snd.comp both_meas).comp measurable_fst
    rw [indepFun_iff_map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable]
    have e : (fun p : Input r J => ((both r p.1).1, (both r p.1).2)) = both r ∘ Prod.fst := rfl
    have e1 : (fun p : Input r J => (both r p.1).1) = Prod.fst ∘ (both r ∘ Prod.fst) := rfl
    have e2 : (fun p : Input r J => (both r p.1).2) = Prod.snd ∘ (both r ∘ Prod.fst) := rfl
    have hb' : (inputs J S).map (both r ∘ Prod.fst) = (coin r).prod volume := by
      rw [← Measure.map_map both_meas measurable_fst, inputs_fst, both_law]
    rw [e, e1, e2, ← Measure.map_map measurable_fst (both_meas.comp measurable_fst), ← Measure.map_map measurable_snd (both_meas.comp measurable_fst), hb',
      Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
end Inputs
end Multi
#print axioms Projection.Law.Walk.recast
#print axioms Multi.inWalk
