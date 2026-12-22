import Pursuit.Exists
import Pursuit.Polygon
import Mathlib.Analysis.InnerProductSpace.Reproducing
/-! Every continuous schedule from zero to the identity has a Gaussian process. The covariance
`S (min s t)` is a positive kernel, so it has a reproducing Hilbert space. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- A time moved into the unit interval. -/
def unit (t : ℝ) : ℝ := max 0 (min t 1)
theorem unit_mem (t : ℝ) : 0 ≤ unit t ∧ unit t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
theorem unit_mono : Monotone unit := fun _ _ h => max_le_max le_rfl (min_le_min_right _ h)
theorem unit_of {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : unit t = t := by rw [unit, min_eq_left h1, max_eq_right h0]

section Kernel
variable (C : Clock r)

theorem S_psd (t : ℝ) : (C.S (unit t)).PosSemidef := by
  have := C.root.add (C.mono 0 _ le_rfl (unit_mem t).1 (unit_mem t).2)
  rwa [add_sub_cancel] at this

theorem S_mono {s t : ℝ} (h : s ≤ t) : (C.S (unit t) - C.S (unit s)).PosSemidef := C.mono _ _ (unit_mem s).1 (unit_mono h) (unit_mem t).2

/-- Positivity of the kernel, with one extra term at a later time. -/
theorem sum_nonneg (T : Finset ℝ) : ∀ (V : ℝ → Ev r) (b : ℝ) (W : Ev r), (∀ s ∈ T, s ≤ b) →
    0 ≤ ∑ s ∈ T, ∑ t ∈ T, ⟪V s, act (C.S (unit (min s t))) (V t)⟫ + 2 * ∑ s ∈ T, ⟪V s, act (C.S (unit s)) W⟫ +
      ⟪W, act (C.S (unit b)) W⟫ := by
  induction T using Finset.induction_on_max with
  | empty => intro V b W _; simpa using act_nonneg (S_psd C b) W
  | insert a T ha ih =>
    intro V b W hb
    have hn : a ∉ T := fun h => (ha a h).false
    have h1 := ih V a (V a + W) fun s hs => (ha s hs).le
    have h2 := act_nonneg (S_mono C (hb a (Finset.mem_insert_self a T))) W
    have h3 : act (C.S (unit b) - C.S (unit a)) W = act (C.S (unit b)) W - act (C.S (unit a)) W := by rw [act, map_sub]; rfl
    rw [h3, inner_sub_right] at h2
    have h4 : ∑ s ∈ T, ⟪V s, act (C.S (unit s)) (V a + W)⟫ = ∑ s ∈ T, ⟪V s, act (C.S (unit s)) (V a)⟫ + ∑ s ∈ T, ⟪V s, act (C.S (unit s)) W⟫ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by rw [map_add, inner_add_right]
    have h5 : ∑ s ∈ insert a T, ∑ t ∈ insert a T, ⟪V s, act (C.S (unit (min s t))) (V t)⟫ =
        ⟪V a, act (C.S (unit a)) (V a)⟫ + 2 * ∑ s ∈ T, ⟪V s, act (C.S (unit s)) (V a)⟫ + ∑ s ∈ T, ∑ t ∈ T, ⟪V s, act (C.S (unit (min s t))) (V t)⟫ := by
      rw [Finset.sum_insert hn, Finset.sum_insert hn, min_self]
      have a1 : ∑ t ∈ T, ⟪V a, act (C.S (unit (min a t))) (V t)⟫ = ∑ s ∈ T, ⟪V s, act (C.S (unit s)) (V a)⟫ :=
        Finset.sum_congr rfl fun s hs => by
          rw [min_eq_right (ha s hs).le, ← act_symm (S_psd C s).1, real_inner_comm]
      have a2 : ∑ s ∈ T, ∑ t ∈ insert a T, ⟪V s, act (C.S (unit (min s t))) (V t)⟫ =
          ∑ s ∈ T, ⟪V s, act (C.S (unit s)) (V a)⟫ + ∑ s ∈ T, ∑ t ∈ T, ⟪V s, act (C.S (unit (min s t))) (V t)⟫ := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s hs => by rw [Finset.sum_insert hn, min_eq_left (ha s hs).le]
      rw [a1, a2]; ring
    have h6 : ⟪V a + W, act (C.S (unit a)) (V a + W)⟫ = ⟪V a, act (C.S (unit a)) (V a)⟫ + 2 * ⟪V a, act (C.S (unit a)) W⟫ + ⟪W, act (C.S (unit a)) W⟫ := by
      have : ⟪W, act (C.S (unit a)) (V a)⟫ = ⟪V a, act (C.S (unit a)) W⟫ := by rw [← act_symm (S_psd C a).1, real_inner_comm]
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, this]; ring
    rw [h5, Finset.sum_insert hn]
    rw [h4, h6] at h1
    linarith

/-- The covariance kernel. -/
def ker : Matrix ℝ ℝ (Ev r →L[ℝ] Ev r) := fun s t => act (C.S (unit (min s t)))

theorem ker_symm (s t : ℝ) (x y : Ev r) : ⟪ker C s t x, y⟫ = ⟪x, ker C s t y⟫ := act_symm (S_psd C _).1 x y

theorem ker_psd : (ker C).PosSemidef := by
  have h0 : (ker C).PosSemidef ↔ (ker C).IsHermitian ∧ ∀ V : ℝ →₀ Ev r,
      0 ≤ RCLike.re (V.sum fun x w => V.sum fun x' w' => ⟪ker C x' x w, w'⟫) := RKHS.posSemidef_tfae.out 0 2
  refine h0.mpr ⟨?_, fun V => ?_⟩
  · ext1 s t
    rw [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => ?_).symm
    rw [ker_symm]; simp only [ker, min_comm]
  · have h := sum_nonneg C V.support V (∑ s ∈ V.support, |s|) 0 fun s hs =>
      (le_abs_self s).trans (Finset.single_le_sum (f := fun s => |s|) (fun _ _ => abs_nonneg _) hs)
    simp only [map_zero, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero] at h
    rw [RCLike.re_to_real, Finsupp.sum]
    refine h.trans_eq (Finset.sum_congr rfl fun s _ => ?_)
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ker_symm]; simp only [ker, min_comm]

instance : Fact (ker C).PosSemidef := ⟨ker_psd C⟩

/-- The Hilbert space of the schedule. -/
abbrev Space := RKHS.OfKernel (ker C)

/-- The index of a coordinate at a time. -/
def vec (t : ℝ) (k : Fin r) : Space C := RKHS.kerFun (Space C) t (EuclideanSpace.single k 1)

theorem vec_inner {s t : ℝ} (hst : s ≤ t) (k l : Fin r) : ⟪vec C s k, vec C t l⟫ = C.S (unit s) k l := by
  have h1 : (act (C.S (unit s)) (EuclideanSpace.single k 1)) l = ∑ j, C.S (unit s) l j * (EuclideanSpace.single k (1:ℝ) : Ev r) j := rfl
  rw [vec, vec, ← RKHS.kernel_inner, RKHS.OfKernel.kernel_ofKernel, ker, min_eq_right hst, real_inner_comm, EuclideanSpace.inner_single_left, h1,
    Finset.sum_eq_single k]
  · have := (S_psd C s).1.apply k l
    simpa using this
  · intro b _ hb; simp [hb]
  · simp

theorem vec_zero (h0 : C.S 0 = 0) (k : Fin r) : vec C 0 k = 0 := by
  have h := vec_inner C (le_refl (0:ℝ)) k k
  rw [unit_of le_rfl zero_le_one, h0] at h
  exact inner_self_eq_zero.mp h
end Kernel

variable {C : Clock r} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (Ψ : Space C →ₗᵢ[ℝ] Lp ℝ 2 P)

/-- The process. -/
def proc (t : ℝ) (ω : Ω) : Ev r := toLp 2 fun k => pickv Ψ (vec C t k) ω

theorem proc_meas (t : ℝ) : Measurable (proc Ψ t) :=
  (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ).measurable.comp (measurable_pi_iff.mpr fun _ => pickv_meas Ψ _)

theorem proc_zero (h0 : C.S 0 = 0) : proc Ψ 0 = 0 := by
  funext ω
  refine (WithLp.ofLp_injective 2) (funext fun k => ?_)
  show pickv Ψ (vec C 0 k) ω = 0
  rw [vec_zero C h0, pickv_zero]; rfl

variable {Ψ} (hΨ : ∀ h t, chi (Ψ h) t = Complex.exp (-((t ^ 2 * ‖h‖ ^ 2 / 2 : ℝ) : ℂ)))
include hΨ

theorem proc_law {s t : ℝ} (hst : s ≤ t) : P.map (proc Ψ t - proc Ψ s) = gau (C.S (unit t) - C.S (unit s)) := by
  have hm : Measurable (proc Ψ t - proc Ψ s) := (proc_meas Ψ t).sub (proc_meas Ψ s)
  have := Measure.isProbabilityMeasure_map (μ := P) hm.aemeasurable
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_multivariateGaussian (S_mono C hst)]
  set g : Space C := ∑ k, x k • (vec C t k - vec C s k) with hg
  have h1 : (fun ω => ⟪(proc Ψ t - proc Ψ s) ω, x⟫) =ᵐ[P] fun ω => 1 * pickv Ψ g ω := by
    have h2 : ∀ᵐ ω ∂P, ∀ k, pickv Ψ (vec C t k) ω - pickv Ψ (vec C s k) ω = pickv Ψ (vec C t k - vec C s k) ω :=
      ae_all_iff.mpr fun k => pickv_sub Ψ _ _
    filter_upwards [h2, pickv_sum Ψ Finset.univ (fun k => x k) fun k => vec C t k - vec C s k] with ω a1 a2
    rw [one_mul, hg, ← a2, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← a1 k]
    show ⟪pickv Ψ (vec C t k) ω - pickv Ψ (vec C s k) ω, x k⟫ = _
    simp
  have h3 : ∫ ω, Complex.exp (((⟪(proc Ψ t - proc Ψ s) ω, x⟫ : ℝ) : ℂ) * Complex.I) ∂P = ∫ ω, Complex.exp (((1 * pickv Ψ g ω : ℝ) : ℂ) * Complex.I) ∂P :=
    integral_congr_ae (h1.mono fun ω hω => by simp only [hω])
  rw [h3, pickv_char hΨ]
  have h4 : ‖g‖ ^ 2 = x.ofLp ⬝ᵥ (C.S (unit t) - C.S (unit s)) *ᵥ x.ofLp := by
    rw [← real_inner_self_eq_norm_sq, hg, sum_inner, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [inner_sum, mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, vec_inner C le_rfl,
      vec_inner C hst, vec_inner C le_rfl, real_inner_comm (vec C s l) (vec C t k), vec_inner C hst, Matrix.sub_apply]
    have h5 : C.S (unit s) l k = C.S (unit s) k l := by
      rw [← vec_inner C le_rfl, ← vec_inner C le_rfl, real_inner_comm]
    rw [h5]; ring
  rw [h4]
  congr 1
  simp

theorem proc_indep {s t : ℝ} (hst : s ≤ t) :
    IndepFun (proc Ψ t - proc Ψ s) (fun ω (p : Iic s × Fin r) => pickv Ψ (vec C p.1 p.2) ω) P := by
  have h1 := pickv_indep hΨ (fun k => vec C t k - vec C s k) (fun p : Iic s × Fin r => vec C p.1 p.2) fun k p => by
    have hp : (p.1 : ℝ) ≤ s := p.1.2
    rw [inner_sub_left, real_inner_comm, vec_inner C (hp.trans hst), real_inner_comm, vec_inner C hp, sub_self]
  have h2 := h1.comp (φ := fun f : Fin r → ℝ => (toLp 2 f : Ev r)) (ψ := id) (PiLp.continuous_toLp 2 fun _ : Fin r => ℝ).measurable measurable_id
  refine h2.congr ?_ Filter.EventuallyEq.rfl
  have h3 : ∀ᵐ ω ∂P, ∀ k, pickv Ψ (vec C t k) ω - pickv Ψ (vec C s k) ω = pickv Ψ (vec C t k - vec C s k) ω :=
    ae_all_iff.mpr fun k => pickv_sub Ψ _ _
  filter_upwards [h3] with ω hω
  refine (WithLp.ofLp_injective 2) (funext fun k => ?_)
  exact (hω k).symm
omit hΨ

/-- **Every continuous schedule that starts at zero has a process**, with any law of the mark. -/
theorem flow_exists.{v} (C : Clock r) (h0 : C.S 0 = 0) {Θ : Type v} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ρ : Measure Θ) [IsProbabilityMeasure ρ] :
    ∃ (Ω : Type v) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ), Nonempty (Flow C ρ μ) := by
  obtain ⟨X, _, P, _, Ψ, hΨ⟩ := isonormal (Space C)
  let Q : Measure (Θ × unitInterval) := ρ.prod volume
  let past (s : ℝ) (ω : (Θ × unitInterval) × X) : (Θ × unitInterval) × (Iic s × Fin r → ℝ) := (ω.1, fun p => pickv Ψ (vec C p.1 p.2) ω.2)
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
    B := fun t ω => proc Ψ t ω.2
    mark := fun ω => ω.1.1
    seed := fun ω => ω.1.2
    adapted := fun t _ _ => ?_
    start_law := ?_
    start_indep := ?_
    law := fun s t hs hst ht => ?_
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
  · have e : (fun ω : (Θ × unitInterval) × X => proc Ψ 0 ω.2) = fun _ => 0 := funext fun ω => congrFun (proc_zero Ψ h0) ω.2
    rw [e, h0, gau_zero, Measure.map_const]; simp
  · have e : (fun ω : (Θ × unitInterval) × X => proc Ψ 0 ω.2) = fun _ => 0 := funext fun ω => congrFun (proc_zero Ψ h0) ω.2
    rw [e]; exact indepFun_const_left (0 : Ev r) _
  · have e : ((fun ω : (Θ × unitInterval) × X => proc Ψ t ω.2) - fun ω => proc Ψ s ω.2) = (proc Ψ t - proc Ψ s) ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map ((proc_meas Ψ t).sub (proc_meas Ψ s)) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    rw [proc_law hΨ hst, unit_of (hs.trans hst) ht, unit_of hs (hst.trans ht)]
  · exact indep_join ((proc_meas Ψ t).sub (proc_meas Ψ s)) (measurable_pi_iff.mpr fun p => pickv_meas Ψ _) (proc_indep hΨ hst)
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

end Multi
#print axioms Multi.flow_exists
