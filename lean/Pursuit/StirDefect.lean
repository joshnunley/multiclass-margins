import Pursuit.StirArray
/-! **The defect of the array against the error of the perturbation**, and the mean of that error over
independent amplitudes. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]
  {r : Type} [Fintype r] [DecidableEq r] {N : ℕ}

/-- The law of one amplitude. -/
abbrev unif : Measure ℝ := volume.restrict (Ioc 1 2)

instance : IsProbabilityMeasure unif := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩

/-- The law of all amplitudes. -/
abbrev amps : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

theorem amps_range : ∀ᵐ x ∂amps, ∀ i, x i ∈ Ioc (1:ℝ) 2 := ae_all_iff.mpr fun i =>
  (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioc)

namespace Stir
variable (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
  {ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)}

/-- The error of one perturbation at given amplitudes. -/
def miss (ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)) (x : J → ℝ) (j : J) : ℝ≥0∞ :=
  drift ((site M ι ν).prod c.μ) (c.base ρ) (c.energy (S.H (Function.update x j 0))) (fun ω z => ψ.g ω (S.aim c j z)) (x j)

variable [StandardBorelSpace U] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- **The defect is at most the error.** -/
theorem defect_le (h : Whole (Measure.pi fun _ : Fin M => ν) c ψ) (F : Framed S s r N) (x : J → ℝ) (j : J) (hx : x j ∈ Ioc (1:ℝ) 2)
    {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ) :
    ENNReal.ofReal |defect (S.arr c ρ ν F.F x) (mono (F.l j)) i f| ≤ ENNReal.ofReal (‖f‖ / F.w j) * S.miss c ρ ν ψ x j := by
  have nU : Nonempty (c.J × U) := by
    have := ρ.nonempty_of_neZero
    infer_instance
  have nz := base_ne c ρ
  set p := S.probe c ρ ν x j h with hp
  set d := Classical.choice (S.drawer c ρ ν x) with hd
  have mc := cell_meas c F.F_meas
  have K (ω) : S.gibbs c ρ x ω = (p.energy (x j)).gibbs ω := by
    change (c.base ρ).tilted _ = (c.base ρ).tilted _
    congr 1
    funext z
    have := S.split_energy c ν x j (x j) h ω z
    rwa [Function.update_eq_self] at this
  have KK : S.gibbs c ρ x = (p.energy (x j)).gibbs := funext K
  have cv (z z' : c.J × U) : p.cov z z' = F.w j * mono (F.l j) (cell c F.F z z') := F.kern j _ (top_le c _ _) _ _
  have hV := F.w_pos j
  have bd (z z' : c.J × U) : |mono (F.l j) (cell c F.F z z')| ≤ S.V j / F.w j := by
    have := p.cov_le z z'
    rw [cv, abs_mul, abs_of_pos hV] at this
    rw [le_div_iff₀' hV]
    exact this
  have e := d.defect_eq mc (mono (F.l j)).continuous.measurable bd i f
  have fm : Measurable fun s : Fin n → c.J × U => f (tableau (cell c F.F) n s) := f.continuous.measurable.comp (tableau_meas mc n)
  have g := p.gap_le (x j) i fm (B := ‖f‖) fun s => f.norm_coe_le_norm _
  have nx (ω) (z : c.J × U) : p.next (x j) ω z = F.w j * ∫ b, mono (F.l j) (cell c F.F z b) ∂(p.energy (x j)).gibbs ω := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun b => cv z b)
  have a1 (m : ℕ) (Φ Ψ : ((((Fin M → Y) × (ι → ℝ)) × c.A)) → (Fin m → c.J × U) → ℝ) (hh : ∀ ω s, Φ ω s = F.w j * Ψ ω s) :
      (p.energy (x j)).av m Φ = F.w j * draws ((site M ι ν).prod c.μ) (S.gibbs c ρ x) m Ψ := by
    have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
    rw [KK, Energy.av, draws, law, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun s => hh ω s)
  have a0 (Φ : (Fin n → c.J × U) → ℝ) : (p.energy (x j)).av n (fun _ s => Φ s) = draws ((site M ι ν).prod c.μ) (S.gibbs c ρ x) n fun _ s => Φ s := by
    have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
    rw [KK, Energy.av, draws, law]
  have gd : p.gap (x j) i (fun s => f (tableau (cell c F.F) n s)) = F.w j * defect (S.arr c ρ ν F.F x) (mono (F.l j)) i f := by
    change _ = F.w j * defect ((((site M ι ν).prod c.μ).prod iid).map (d.sheet (cell c F.F))) (mono (F.l j)) i f
    rw [e, Probe.gap, a0, a1 n _ (fun ω s => f (tableau (cell c F.F) n s) * ∫ b, mono (F.l j) (cell c F.F (s i) b) ∂S.gibbs c ρ x ω) fun ω s => by rw [nx, KK]; ring,
      a1 1 _ (fun ω s => ∫ b, mono (F.l j) (cell c F.F (s 0) b) ∂S.gibbs c ρ x ω) fun ω s => by rw [nx, KK]]
    have t : ∑ i' : Fin n, (if i = i' then 0 else (p.energy (x j)).av n fun _ s => f (tableau (cell c F.F) n s) * p.cov (p.τ (s i)) (p.τ (s i'))) =
        F.w j * ∑ i' : Fin n, if i = i' then 0 else draws ((site M ι ν).prod c.μ) (S.gibbs c ρ x) n fun _ s => f (tableau (cell c F.F) n s) * mono (F.l j) (cell c F.F (s i) (s i')) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      split_ifs
      · rw [mul_zero]
      · exact a1 n _ _ fun ω s => by
          change _ * p.cov (s i) (s i') = _
          rw [cv]; ring
    rw [t]; ring
  have x1 : 1 ≤ |x j| := hx.1.le.trans (le_abs_self _)
  have b1 : F.w j * |defect (S.arr c ρ ν F.F x) (mono (F.l j)) i f| ≤ |x j| * |p.gap (x j) i fun s => f (tableau (cell c F.F) n s)| := by
    rw [gd, abs_mul, abs_of_pos hV]
    exact le_mul_of_one_le_left (mul_nonneg hV.le (abs_nonneg _)) x1
  have q := (ENNReal.ofReal_le_ofReal b1).trans g
  have dr : drift (ψ.pull (S.aim_meas c j)).P (c.base ρ) p.H p.g (x j) = S.miss c ρ ν ψ x j := by
    have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
    rw [law]; rfl
  rw [dr, ENNReal.ofReal_mul hV.le] at q
  rw [ENNReal.ofReal_div_of_pos hV, ENNReal.mul_div_right_comm.symm]
  refine (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hV).ne') (Or.inl ENNReal.ofReal_ne_top)).mpr ?_
  rwa [mul_comm]

omit [StandardBorelSpace U] in
/-- The error is measurable in the amplitudes and in parameters of the base energy. -/
theorem miss_meas {Θ : Type} [MeasurableSpace Θ] (T : Θ → Stir ι k Y M U J)
    (hB : Measurable fun q : (Θ × ((Fin M → Y) × Coef ι k)) × U => (T q.1.1).B q.1.2.1 q.1.2.2 q.2) (ht : ∀ θ, (T θ).t = S.t) (j : J) :
    Measurable fun q : Θ × (J → ℝ) => (T q.1).miss c ρ ν ψ q.2 j := by
  have ev (θ : Θ) : (T θ).aim c j = S.aim c j := by funext z; simp only [aim, ht]
  have um : Measurable fun q : Θ × (J → ℝ) => Function.update q.2 j 0 := by
    refine measurable_pi_lambda _ fun i => ?_
    by_cases hi : i = j
    · subst hi; simp only [Function.update_self]; exact measurable_const
    · simp only [Function.update_of_ne hi]; exact (measurable_pi_apply i).comp measurable_snd
  have hm : Measurable fun q : ((Θ × (J → ℝ)) × (((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ))) × U => (T q.1.1.1).H (Function.update q.1.1.2 j 0) q.1.2 q.2 := by
    have mk : Measurable fun q : ((Θ × (J → ℝ)) × (((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ))) × U => (Fin.cons q.1.2.1.2 q.1.2.2 : Coef ι k) :=
      cons_meas.comp (measurable_fst.snd.fst.snd.prodMk measurable_fst.snd.snd)
    simp only [H, ht]
    refine Measurable.add (hB.comp ((measurable_fst.fst.fst.prodMk (measurable_fst.snd.fst.fst.prodMk mk)).prodMk measurable_snd)) ?_
    exact Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp (um.comp measurable_fst.fst)).mul ((S.pair_meas i).comp (mk.prodMk measurable_snd))
  have em : Measurable fun q : ((Θ × (J → ℝ)) × (((Fin M → Y) × (ι → ℝ)) × c.A)) × (c.J × U) => c.energy ((T q.1.1.1).H (Function.update q.1.1.2 j 0)) q.1.2 q.2 := by
    have m : Measurable fun q : c.J × (((Θ × (J → ℝ)) × (((Fin M → Y) × (ι → ℝ)) × c.A)) × U) =>
        Real.log (c.w q.1 (c.forget q.2.1.2.2)) + (T q.2.1.1.1).H (Function.update q.2.1.1.2 j 0) (q.2.1.2.1, c.br q.1 q.2.1.2.2) q.2.2 :=
      measurable_from_prod_countable_right fun i => ((c.wm i).comp (c.proj.measurable.comp measurable_fst.snd.snd)).log.add
        (hm.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ((c.brm i).comp measurable_fst.snd.snd))).prodMk measurable_snd))
    exact m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have gm : Measurable (Function.uncurry fun (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z : c.J × U) => ψ.g ω (S.aim c j z)) :=
    comp2 ψ.meas measurable_fst ((S.aim_meas c j).comp measurable_snd)
  have ym : Measurable fun q : Θ × (J → ℝ) => q.2 j := (measurable_pi_apply j).comp measurable_snd
  simp only [miss, ev]
  exact drift_meas (A := Θ × (J → ℝ)) (H := fun q => c.energy ((T q.1).H (Function.update q.2 j 0))) em gm ym

omit [StandardBorelSpace U] in
theorem miss_meas_one (j : J) : Measurable fun x : J → ℝ => S.miss c ρ ν ψ x j := by
  have bm : Measurable fun q : (Unit × ((Fin M → Y) × Coef ι k)) × U => S.B q.1.2.1 q.1.2.2 q.2 :=
    S.B_meas.comp ((measurable_fst.snd.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd)
  have mu := S.miss_meas c ρ ν (ψ := ψ) (fun _ : Unit => S) bm (fun _ => rfl) j
  have mp : Measurable fun x : J → ℝ => ((), x) := measurable_const.prodMk measurable_id
  have := mu.comp mp
  simp only [Function.comp_def] at this
  exact this

/-- Replacing one amplitude by an independent one. -/
theorem replace_mean {f : (ℕ → ℝ) → ℝ≥0∞} (hf : Measurable f) (n : ℕ) {C : ℝ≥0∞} (h : ∀ᵐ x ∂amps, ∫⁻ y in Ioc (1:ℝ) 2, f (Function.update x n y) ≤ C) :
    ∫⁻ x, f x ∂amps ≤ C := by
  have R := Field.replace (κ := ℕ) unif n
  have e := R.lintegral_comp hf
  have mm : Measurable fun p : ℝ × (ℕ → ℝ) => f (Function.update p.2 n p.1) := hf.comp R.measurable
  rw [← e, lintegral_prod_symm _ mm.aemeasurable]
  exact (lintegral_mono_ae h).trans (by simp)

omit [StandardBorelSpace U] in
/-- **The mean error over all amplitudes.** -/
theorem miss_mean (h0 : ∀ i, 0 < s i) (hM : 0 < M) (h : Whole (Measure.pi fun _ : Fin M => ν) c ψ) (nm : J → ℕ) (hn : Function.Injective nm) (j : J) (hV : 0 < S.V j)
    {L₁ : ℝ} (h1 : ∀ x : J → ℝ, (∀ i, x i ∈ room) → ∀ u, len (∑ i, x i • S.t i u 0) ≤ L₁) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∫⁻ x, S.miss c ρ ν ψ (fun i => x (nm i)) j ∂amps ≤
      ENNReal.ofReal (4 * √(S.V j) + 3 * (2 * c.noise + 3 * (S.r * √M) + 6 * (S.L + L₁)) / a + 10 * S.V j * a) := by
  have mn : Measurable fun x : ℕ → ℝ => fun i => x (nm i) := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have mf : Measurable fun x : ℕ → ℝ => S.miss c ρ ν ψ (fun i => x (nm i)) j := (S.miss_meas_one c ρ ν j).comp mn
  refine replace_mean mf (nm j) ?_
  have e (y : ℝ) (x : ℕ → ℝ) : (fun i => Function.update x (nm j) y (nm i)) = Function.update (fun i => x (nm i)) j y := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · rw [Function.update_of_ne hi, Function.update_of_ne (hn.ne hi)]
  filter_upwards [amps_range] with x hx
  have b := S.drift_small c ρ ν h0 hM (fun i => x (nm i)) j hV h (L₁ := L₁) (fun y hy u => h1 _ (fun i => by
    by_cases hi : i = j
    · subst hi; rwa [Function.update_self]
    · rw [Function.update_of_ne hi]
      have := hx (nm i)
      exact ⟨by linarith [this.1], by linarith [this.2]⟩) u) ha ha'
  have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
  rw [law] at b
  refine (le_of_eq (lintegral_congr fun y => ?_)).trans b
  rw [e, miss, Function.update_self, Function.update_idem]
  rfl
end Stir
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.defect_le
#print axioms Projection.Gibbs.Stir.miss_mean
