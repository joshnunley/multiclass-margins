import Pursuit.Isonormal
import Pursuit.Compare
import Pursuit.Quad
import Pursuit.Merge
/-! Every schedule has a process, on some probability space. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- The indicator of the interval from zero to `x`. -/
def stepv (x : ℝ) : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 (measurableSet_Ioc (a := (0:ℝ)) (b := x)) (by simp) 1

theorem stepv_inner {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ⟪stepv x, stepv y⟫ = x := by
  rw [stepv, stepv, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one _ _ (by simp) (by simp), Ioc_inter_Ioc, sup_idem, min_eq_left hxy]
  simp [hx]

theorem stepv_zero : stepv 0 = 0 := by
  have h : ⟪stepv 0, stepv 0⟫ = 0 := stepv_inner le_rfl le_rfl
  exact inner_self_eq_zero.mp h

namespace Sched
variable (S : Sched r)

theorem cov_mono {s t : ℝ} (hst : s ≤ t) : (S.cov t - S.cov s).PosSemidef := by
  rw [cov, cov, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun j _ => ?_
  rw [← sub_smul]
  exact (S.psd j).smul (sub_nonneg.mpr (part_mono (by linarith)))

/-- The space that carries the process. -/
abbrev Space := PiLp 2 fun _ : Fin S.m × Fin r => Lp ℝ 2 (volume : Measure ℝ)

/-- Square roots of the increments. -/
def root (j : ℕ) : Mt r := (sq_tilt (S.psd j)).choose
theorem root_herm (j : ℕ) : (S.root j).IsHermitian := (sq_tilt (S.psd j)).choose_spec.1
theorem root_sq (j : ℕ) : S.root j * S.root j = S.a j := (sq_tilt (S.psd j)).choose_spec.2

/-- The index of a coordinate at a time. -/
def vec (t : ℝ) (k : Fin r) : S.Space := toLp 2 fun p => S.root p.1 k p.2 • stepv (part (t - p.1))

theorem vec_inner {s t : ℝ} (hst : s ≤ t) (k l : Fin r) : ⟪S.vec s k, S.vec t l⟫ = S.cov s k l := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have h1 (j : Fin S.m) : ∑ i : Fin r, ⟪(S.vec s k : S.Space) (j, i), (S.vec t l : S.Space) (j, i)⟫ = part (s - j) * S.a j k l := by
    have h2 (i : Fin r) : ⟪(S.vec s k : S.Space) (j, i), (S.vec t l : S.Space) (j, i)⟫ = part (s - j) * (S.root j k i * S.root j i l) := by
      show ⟪S.root j k i • stepv (part (s - j)), S.root j l i • stepv (part (t - j))⟫ = _
      rw [real_inner_smul_left, real_inner_smul_right, stepv_inner (part_nonneg _) (part_mono (by linarith))]
      have h3 : S.root j l i = S.root j i l := by simpa using (S.root_herm j).apply i l
      rw [h3]; ring
    simp_rw [h2]
    rw [← Finset.mul_sum, ← Matrix.mul_apply, S.root_sq]
  simp_rw [h1]
  rw [cov, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range fun j => (part (s - j) • S.a j) k l]
  rfl

theorem vec_zero (k : Fin r) : S.vec 0 k = 0 := by
  refine (WithLp.ofLp_injective 2) (funext fun p => ?_)
  show S.root p.1 k p.2 • stepv (part (0 - p.1)) = 0
  rw [part_of_le (by have : (0:ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _; linarith), stepv_zero, smul_zero]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Ψ : S.Space →ₗᵢ[ℝ] Lp ℝ 2 P)

/-- The process. -/
def proc (t : ℝ) (ω : Ω) : Ev r := toLp 2 fun k => pickv Ψ (S.vec t k) ω

theorem proc_meas (t : ℝ) : Measurable (S.proc Ψ t) :=
  (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ).measurable.comp (measurable_pi_iff.mpr fun _ => pickv_meas Ψ _)

theorem proc_zero : S.proc Ψ 0 = 0 := by
  funext ω
  refine (WithLp.ofLp_injective 2) (funext fun k => ?_)
  show pickv Ψ (S.vec 0 k) ω = 0
  rw [vec_zero, pickv_zero]; rfl

variable {Ψ} (hΨ : ∀ h t, chi (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))
include hΨ

theorem proc_law {s t : ℝ} (hst : s ≤ t) : P.map (S.proc Ψ t - S.proc Ψ s) = gau (S.cov t - S.cov s) := by
  have hm : Measurable (S.proc Ψ t - S.proc Ψ s) := (S.proc_meas Ψ t).sub (S.proc_meas Ψ s)
  have := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_multivariateGaussian (S.cov_mono hst)]
  set g : S.Space := ∑ k, x k • (S.vec t k - S.vec s k) with hg
  have h1 : (fun ω => ⟪(S.proc Ψ t - S.proc Ψ s) ω, x⟫) =ᵐ[P] fun ω => 1 * pickv Ψ g ω := by
    have h2 : ∀ᵐ ω ∂P, ∀ k, pickv Ψ (S.vec t k) ω - pickv Ψ (S.vec s k) ω = pickv Ψ (S.vec t k - S.vec s k) ω :=
      ae_all_iff.mpr fun k => pickv_sub Ψ _ _
    filter_upwards [h2, pickv_sum Ψ Finset.univ (fun k => x k) fun k => S.vec t k - S.vec s k] with ω a1 a2
    rw [one_mul, hg, ← a2, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← a1 k]
    show ⟪pickv Ψ (S.vec t k) ω - pickv Ψ (S.vec s k) ω, x k⟫ = _
    simp
  have h3 : ∫ ω, Complex.exp (((⟪(S.proc Ψ t - S.proc Ψ s) ω, x⟫ : ℝ) : ℂ) * Complex.I) ∂P = ∫ ω, Complex.exp (((1 * pickv Ψ g ω : ℝ) : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (h1.mono fun ω hω => by simp only [hω])
  rw [h3, pickv_char hΨ]
  have h4 : ‖g‖ ^ 2 = x.ofLp ⬝ᵥ (S.cov t - S.cov s) *ᵥ x.ofLp := by
    rw [← real_inner_self_eq_norm_sq, hg, sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, S.vec_inner le_rfl,
      S.vec_inner hst, S.vec_inner le_rfl, real_inner_comm (S.vec s l) (S.vec t k), S.vec_inner hst, Matrix.sub_apply]
    have h5 : S.cov s l k = S.cov s k l := by
      rw [← S.vec_inner le_rfl, ← S.vec_inner le_rfl, real_inner_comm]
    rw [h5]; ring
  rw [h4]
  congr 1
  simp

theorem proc_indep {s t : ℝ} (hst : s ≤ t) :
    IndepFun (S.proc Ψ t - S.proc Ψ s) (fun ω (p : Iic s × Fin r) => pickv Ψ (S.vec p.1 p.2) ω) P := by
  have h1 := pickv_indep hΨ (fun k => S.vec t k - S.vec s k) (fun p : Iic s × Fin r => S.vec p.1 p.2) fun k p => by
    have hp : (p.1 : ℝ) ≤ s := p.1.2
    rw [inner_sub_left, real_inner_comm, S.vec_inner (hp.trans hst), real_inner_comm, S.vec_inner hp, sub_self]
  have h2 := h1.comp (φ := fun f : Fin r → ℝ => (toLp 2 f : Ev r)) (ψ := id) (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ).measurable measurable_id
  refine h2.congr ?_ Filter.EventuallyEq.rfl
  have h3 : ∀ᵐ ω ∂P, ∀ k, pickv Ψ (S.vec t k) ω - pickv Ψ (S.vec s k) ω = pickv Ψ (S.vec t k - S.vec s k) ω :=
    ae_all_iff.mpr fun k => pickv_sub Ψ _ _
  filter_upwards [h3] with ω hω
  refine (WithLp.ofLp_injective 2) (funext fun k => ?_)
  exact (hω k).symm
end Sched

/-- Independence is kept when an independent factor joins one side. -/
theorem indep_join {A X U V : Type*} [MeasurableSpace A] [MeasurableSpace X] [MeasurableSpace U] [MeasurableSpace V] {Q : Measure A}
    {P : Measure X} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] {f : X → U} {g : X → V} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g P) : IndepFun (fun ω : A × X => f ω.2) (fun ω : A × X => (ω.1, g ω.2)) (Q.prod P) := by
  have hf' : Measurable fun ω : A × X => f ω.2 := hf.comp measurable_snd
  have hg' : Measurable fun ω : A × X => (ω.1, g ω.2) := measurable_fst.prodMk (hg.comp measurable_snd)
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) hf'.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) hg'.aemeasurable
  have := Measure.isProbabilityMeasure_map (μ := Q.prod P) (hf'.prodMk hg').aemeasurable
  rw [indepFun_iff_map_prod_eq_prod_map_map hf'.aemeasurable hg'.aemeasurable]
  refine Measure.ext_prod₃ fun {s t u} hs ht hu => ?_
  rw [Measure.prod_prod, Measure.map_apply (hf'.prodMk hg') (hs.prod (ht.prod hu)), Measure.map_apply hf' hs, Measure.map_apply hg' (ht.prod hu)]
  have e1 : (fun ω : A × X => (f ω.2, ω.1, g ω.2)) ⁻¹' (s ×ˢ t ×ˢ u) = t ×ˢ (f ⁻¹' s ∩ g ⁻¹' u) := by ext ω; simp; tauto
  have e2 : (fun ω : A × X => f ω.2) ⁻¹' s = univ ×ˢ (f ⁻¹' s) := by ext ω; simp
  have e3 : (fun ω : A × X => (ω.1, g ω.2)) ⁻¹' (t ×ˢ u) = t ×ˢ (g ⁻¹' u) := by ext ω; simp
  rw [e1, e2, e3, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, h.measure_inter_preimage_eq_mul _ _ hs hu, measure_univ, one_mul]
  ring

/-- **Every schedule has a process.** -/
theorem system_exists.{v} (S : Sched r) {Θ : Type v} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ρ : Measure Θ) [IsProbabilityMeasure ρ] :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ), Nonempty (System S ρ μ) := by
  obtain ⟨X, _, P, _, Ψ, hΨ⟩ := isonormal S.Space
  let Q : Measure (Θ × unitInterval) := ρ.prod volume
  let past (s : ℝ) (ω : (Θ × unitInterval) × X) : (Θ × unitInterval) × (Iic s × Fin r → ℝ) := (ω.1, fun p => pickv Ψ (S.vec p.1 p.2) ω.2)
  have hpast (s) : Measurable (past s) := measurable_fst.prodMk (measurable_pi_iff.mpr fun p => (pickv_meas Ψ _).comp measurable_snd)
  let F : Filtration ℝ (inferInstance : MeasurableSpace ((Θ × unitInterval) × X)) :=
    { seq := fun s => MeasurableSpace.comap (past s) inferInstance
      mono' := fun s t hst => by
        let c (z : (Θ × unitInterval) × (Iic t × Fin r → ℝ)) : (Θ × unitInterval) × (Iic s × Fin r → ℝ) :=
          (z.1, fun p => z.2 (⟨p.1, le_trans p.1.2 hst⟩, p.2))
        have hc : Measurable c := measurable_fst.prodMk (measurable_pi_iff.mpr fun p => (measurable_pi_apply _).comp measurable_snd)
        have e : past s = c ∘ past t := rfl
        show MeasurableSpace.comap (past s) _ ≤ MeasurableSpace.comap (past t) _
        rw [e, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono hc.comap_le
      le' := fun s => (hpast s).comap_le }
  have hself (s) : Measurable[F s] (past s) := comap_measurable _
  have hmk : Measurable fun z : (Θ × unitInterval) × (Iic (0:ℝ) × Fin r → ℝ) => z.1.1 := measurable_fst.comp measurable_fst
  have hsd : Measurable fun z : (Θ × unitInterval) × (Iic (0:ℝ) × Fin r → ℝ) => z.1.2 := measurable_snd.comp measurable_fst
  refine ⟨(Θ × unitInterval) × X, inferInstance, Q.prod P, inferInstance, ⟨{
    F := F
    B := fun t ω => S.proc Ψ t ω.2
    mark := fun ω => ω.1.1
    seed := fun ω => ω.1.2
    adapted := fun t _ _ => ?_
    start := ?_
    law := fun s t _ hst _ => ?_
    indep := fun s t _ hst _ => ?_
    mark_meas := hmk.comp (hself 0)
    mark_law := ?_
    seed_meas := hsd.comp (hself 0)
    seed_law := ?_
    seed_indep := ?_ }⟩⟩
  · have h1 : Measurable fun z : (Θ × unitInterval) × (Iic t × Fin r → ℝ) => (toLp 2 fun k => z.2 (⟨t, mem_Iic.mpr le_rfl⟩, k) : Ev r) :=
      (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ).measurable.comp (measurable_pi_iff.mpr fun k =>
        (measurable_pi_apply (X := fun _ : Iic t × Fin r => ℝ) ((⟨t, mem_Iic.mpr le_rfl⟩ : Iic t), k)).comp measurable_snd)
    exact h1.comp (hself t)
  · funext ω; exact congrFun (S.proc_zero Ψ) ω.2
  · have e : ((fun ω : (Θ × unitInterval) × X => S.proc Ψ t ω.2) - fun ω => S.proc Ψ s ω.2) = (S.proc Ψ t - S.proc Ψ s) ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map ((S.proc_meas Ψ t).sub (S.proc_meas Ψ s)) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact S.proc_law hΨ hst
  · exact indep_join ((S.proc_meas Ψ t).sub (S.proc_meas Ψ s)) (measurable_pi_iff.mpr fun p => pickv_meas Ψ _) (S.proc_indep hΨ hst)
  · have e : (fun ω : (Θ × unitInterval) × X => ω.1.1) = Prod.fst ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  · have e : (fun ω : (Θ × unitInterval) × X => ω.1.2) = Prod.snd ∘ Prod.fst := rfl
    rw [e, ← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ, one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  · have h1 : IndepFun (Prod.fst : Θ × unitInterval → Θ) Prod.snd Q := indepFun_prod (X := id) (Y := id) measurable_id measurable_id
    change IndepFun (Prod.fst ∘ Prod.fst) (Prod.snd ∘ Prod.fst) (Q.prod P)
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp measurable_fst).aemeasurable (measurable_snd.comp measurable_fst).aemeasurable]
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable] at h1
    have h2 : (Q.prod P).map Prod.fst = Q := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [← h2, Measure.map_map (measurable_fst.prodMk measurable_snd) measurable_fst, Measure.map_map measurable_fst measurable_fst,
      Measure.map_map measurable_snd measurable_fst] at h1
    exact h1
end Projection.Law
#print axioms Projection.Law.system_exists
