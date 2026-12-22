import Pursuit.GroveBoth
import Pursuit.Drawn
import Pursuit.LeafDraws
import Pursuit.Sway
/-! **Averages over drawn leaves and states.** Leaves and states are drawn from the reweighted masses.
An average of a function of the table of common depths, times a function of the marks and the states
of two draws, is an average over the masses alone. The second factor is replaced by its mean for the
law of the marks along two branches with the given common depth. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color
variable {X P U : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] {κ : Measure X} {b : X → ℝ} {k : ℕ} {s : Fin k → ℝ}

/-- The law of the state at given marks. -/
def post (ρ : Measure U) [SFinite ρ] {Z : Type} [MeasurableSpace Z] (H : Z → U → ℝ) : Kernel Z U :=
  (Kernel.const Z ρ).withDensity fun z u => ENNReal.ofReal (Real.exp (H z u) / ∫ u', Real.exp (H z u') ∂ρ)

theorem post_apply {ρ : Measure U} [SFinite ρ] {Z : Type} [MeasurableSpace Z] {H : Z → U → ℝ} (hH : Measurable (Function.uncurry H)) (z : Z) :
    post ρ H z = ρ.tilted (H z) := by
  have zm : Measurable fun z => ∫ u, Real.exp (H z u) ∂ρ := (hH.exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable
  have dm : Measurable (Function.uncurry fun z u => ENNReal.ofReal (Real.exp (H z u) / ∫ u', Real.exp (H z u') ∂ρ)) :=
    (hH.exp.div (zm.comp measurable_fst)).ennreal_ofReal
  exact Kernel.withDensity_apply (Kernel.const Z ρ) dm z

/-- A constant does not change a reweighted law. -/
theorem tilted_shift (ρ : Measure U) (C : ℝ) (h : U → ℝ) : ρ.tilted (fun u => C + h u) = ρ.tilted h := by
  unfold Measure.tilted
  congr 1
  funext u
  have e : ∫ u, Real.exp (C + h u) ∂ρ = Real.exp C * ∫ u, Real.exp (h u) ∂ρ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => Real.exp_add _ _)
  rw [e, Real.exp_add, mul_div_mul_left _ _ (Real.exp_pos C).ne']

variable {ρ : Measure U} [IsProbabilityMeasure ρ] {a : P → ℝ} {H : P × (Fin k → X) → U → ℝ}

theorem Load.markov (h : Load b a H) : IsMarkovKernel (post ρ H) :=
  ⟨fun z => by rw [post_apply h.meas]; exact isProbabilityMeasure_tilted (h.int z)⟩

/-- The law of two states at the ends of two branches. -/
def duo (ρ : Measure U) [SFinite ρ] (H : P × (Fin k → X) → U → ℝ) : Kernel (P × ((Fin k → X) × (Fin k → X))) (U × U) :=
  ((post ρ H).comap (fun q => (q.1, q.2.1)) (measurable_fst.prodMk measurable_snd.fst)) ×ₖ
    ((post ρ H).comap (fun q => (q.1, q.2.2)) (measurable_fst.prodMk measurable_snd.snd))

theorem Load.duo_apply (h : Load b a H) (q : P × ((Fin k → X) × (Fin k → X))) : duo ρ H q = (post ρ H (q.1, q.2.1)).prod (post ρ H (q.1, q.2.2)) := by
  have := h.markov (ρ := ρ)
  rw [duo, Kernel.prod_apply]; rfl

theorem Load.duo_markov (h : Load b a H) : IsMarkovKernel (duo ρ H) := by
  have := h.markov (ρ := ρ)
  unfold duo; infer_instance

/-- The law of the common data, the marks along two branches with a given common depth, and the two states. -/
def pairLaw (κ : Measure X) [IsProbabilityMeasure κ] (s : Fin k → ℝ) (ρ : Measure U) [SFinite ρ] (H : P × (Fin k → X) → U → ℝ) (σ : Measure P) (d : ℕ) :
    Measure ((P × ((Fin k → X) × (Fin k → X))) × (U × U)) := (σ ⊗ₘ lanes κ k s (pool ρ H) d) ⊗ₘ duo ρ H

variable [IsProbabilityMeasure κ] {σ : Measure P} [IsProbabilityMeasure σ]

theorem Load.pair_prob (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) (d : ℕ) : IsProbabilityMeasure (pairLaw κ s ρ H σ d) := by
  have := h.duo_markov (ρ := ρ)
  have := (h.tame (ρ := ρ)).lanes hb hs d
  unfold pairLaw; infer_instance

instance leaf_sigma (c : Bush κ k s) (y : c.B) : SigmaFinite (c.leafLaw y) := SigmaFinite.withDensity_of_ne_top' fun _ => ENNReal.ofReal_ne_top

theorem Bush.leaf_prob (c : Bush κ k s) : ∀ᵐ y ∂c.ν, IsProbabilityMeasure (c.leafLaw y) := by
  filter_upwards [c.moments.pos, c.total] with y hy ht
  have sm : Summable fun i => c.w i y := by
    by_contra hn
    rw [tsum_eq_zero_of_not_summable hn] at ht
    exact hy.ne ht
  refine ⟨?_⟩
  have e := lintegral_countable' (μ := c.leafLaw y) fun _ => 1
  simp only [lintegral_const, one_mul] at e
  rw [e, tsum_congr fun i => c.leafLaw_single y i, ← ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (c.w0 i y).le hy.le) (sm.div_const _), tsum_div_const, ht, div_self hy.ne', ENNReal.ofReal_one]

theorem Bush.draw_meas (c : Bush κ k s) {n : ℕ} (j : Fin n → c.J) : Measurable fun y => (Measure.pi fun _ : Fin n => c.leafLaw y) {j} := by
  simp_rw [Measure.pi_singleton, c.leafLaw_single]
  exact Finset.measurable_fun_prod _ fun i _ => ((c.wm (j i)).div c.moments.meas).ennreal_ofReal

/-- What the reweighting does to the leaves and the marks. -/
structure Turned (c : Bush κ k s) (ρ : Measure U) (H : P × (Fin k → X) → U → ℝ) (ω : P × c.A) (r : c.A) : Prop where
  prob : IsProbabilityMeasure ((c.base ρ).tilted (c.energy H ω))
  leaf : IsProbabilityMeasure (c.leafLaw (c.forget r))
  leaves : ∃ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) ∧ (∀ i, c.br (π i) ω.2 = c.br i r) ∧
    ((c.base ρ).tilted (c.energy H ω)).map Prod.fst = (c.leafLaw (c.forget r)).map π

theorem Bush.leaf_map (c : Bush κ k s) (h : Load b a H) {ω : P × c.A} {y : c.B} {v : ℝ} (S : Swayed c ρ H v ω y) (π : Equiv.Perm c.J)
    (hw : ∀ i, c.w (π i) (c.forget ω.2) * Real.exp (pool ρ H (ω.1, c.br (π i) ω.2)) = Real.exp v * c.w i y) :
    ((c.base ρ).tilted (c.energy H ω)).map Prod.fst = (c.leafLaw y).map π := by
  refine Measure.ext_of_singleton fun j => ?_
  obtain ⟨i, rfl⟩ := π.surjective j
  have pm : Measurable π := measurable_of_countable _
  rw [Measure.map_apply measurable_fst (measurableSet_singleton _), Measure.map_apply pm (measurableSet_singleton _),
    show π ⁻¹' {π i} = {i} by ext x; simp, c.leafLaw_single, tilted_apply_eq_ofReal_integral' _ (measurable_fst (measurableSet_singleton _)), S.sum, integral_div,
    show (Prod.fst ⁻¹' {π i} : Set (c.J × U)) = {π i} ×ˢ univ by ext x; simp, setIntegral_prod _ S.int.integrableOn, integral_singleton]
  simp only [Measure.restrict_univ, c.one_leaf h ω, hw]
  congr 1
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [mul_div_mul_left _ _ (Real.exp_pos _).ne']

/-- **The reweighted tree with its marks.** -/
theorem Bush.turned (c : Bush κ k s) (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) (σ : Measure P) [IsProbabilityMeasure σ] :
    ∃ r : P × c.A → c.A, Measurable r ∧
      (∀ i j, MeasurePreserving (fun ω => (c.forget (r ω), (ω.1, (c.br i (r ω), c.br j (r ω))))) (σ.prod c.μ) (c.ν.prod (σ ⊗ₘ lanes κ k s (pool ρ H) (c.dist i j)))) ∧
      MeasurePreserving (fun ω => (c.forget (r ω), (ω.1, fun i => c.br i (r ω)))) (σ.prod c.μ) (c.ν.prod (σ ⊗ₘ (grove κ k s (pool ρ H)).map (pick c.path))) ∧
      ∀ᵐ ω ∂σ.prod c.μ, Turned c ρ H ω (r ω) := by
  obtain ⟨d, h1, h2, h3, h4, h5, -, h7, -, h9⟩ := c.run hb (h.tame (ρ := ρ))
  have eo : σ ⊗ₘ d.original = σ.prod c.μ := by
    rw [show d.original = Kernel.const P c.μ from Kernel.ext h1, Measure.compProd_const]
  have mp := (d.coupled σ).2
  have al := h7.joint σ
  rw [eo] at mp al
  rw [h2] at mp
  have mr : Measurable fun ω : P × c.A => d.relabel ω.1 ω.2 := d.mr
  refine ⟨fun ω => d.relabel ω.1 ω.2, mr, fun i j => ?_, ?_, ?_⟩
  · have mk := (h.tame (ρ := ρ)).lanes hb hs (c.dist i j)
    have mb : Measurable fun ω : P × c.A => (c.br i (d.relabel ω.1 ω.2), c.br j (d.relabel ω.1 ω.2)) := ((c.brm i).comp mr).prodMk ((c.brm j).comp mr)
    have mT : Measurable fun ω : P × c.A => (c.forget (d.relabel ω.1 ω.2), (ω.1, (c.br i (d.relabel ω.1 ω.2), c.br j (d.relabel ω.1 ω.2)))) :=
      (c.proj.measurable.comp mr).prodMk (measurable_fst.prodMk mb)
    refine ⟨mT, (Measure.prod_eq fun S V hS hV => ?_).symm⟩
    rw [Measure.map_apply mT (hS.prod hV), Measure.prod_apply (mT (hS.prod hV)), Measure.compProd_apply hV, ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hV)]
    refine lintegral_congr fun p => ?_
    have q := (h9.1.two p i j).comp (d.transfer p).transport
    rw [h1, h2, h3] at q
    have e := congrArg (fun ν : Measure (c.B × ((Fin k → X) × (Fin k → X))) => ν (S ×ˢ (Prod.mk p ⁻¹' V))) q.map_eq
    rw [Measure.map_apply q.measurable (hS.prod (measurable_prodMk_left hV)), Measure.prod_prod] at e
    exact e
  · have mk := (h.tame (ρ := ρ)).grove hb hs
    have mk' : IsMarkovKernel ((grove κ k s (pool ρ H)).map (pick c.path)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
    have mb : Measurable fun (ω : P × c.A) i => c.br i (d.relabel ω.1 ω.2) := measurable_pi_lambda _ fun i => (c.brm i).comp mr
    have mT : Measurable fun ω : P × c.A => (c.forget (d.relabel ω.1 ω.2), (ω.1, fun i => c.br i (d.relabel ω.1 ω.2))) :=
      (c.proj.measurable.comp mr).prodMk (measurable_fst.prodMk mb)
    refine ⟨mT, (Measure.prod_eq fun S V hS hV => ?_).symm⟩
    rw [Measure.map_apply mT (hS.prod hV), Measure.prod_apply (mT (hS.prod hV)), Measure.compProd_apply hV, ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hV)]
    refine lintegral_congr fun p => ?_
    have q := (h9.2 p).comp (d.transfer p).transport
    rw [h1, h2, h3] at q
    have e := congrArg (fun ν : Measure (c.B × (c.J → Fin k → X)) => ν (S ×ˢ (Prod.mk p ⁻¹' V))) q.map_eq
    rw [Measure.map_apply q.measurable (hS.prod (measurable_prodMk_left hV)), Measure.prod_prod] at e
    rw [Kernel.map_apply _ (pick_meas _)]
    exact e
  · filter_upwards [al, mp.quasiMeasurePreserving.ae c.moments.pos, mp.quasiMeasurePreserving.ae c.total, mp.quasiMeasurePreserving.ae c.leaf_prob] with ω ⟨π, hπ⟩ hy ht hp
    have hw (i : c.J) : c.w (π i) (c.forget ω.2) * Real.exp (pool ρ H (ω.1, c.br (π i) ω.2)) = Real.exp (root κ s ρ H ω.1) * c.w i (d.shifted ω) := by
      have := hπ.weight i
      rw [h3, h5] at this
      simpa [leafValue, root] using this
    have S := c.swayed h ω _ _ hy ht π hπ.level hw
    have es : d.shifted ω = c.forget (d.relabel ω.1 ω.2) := by rw [← h3]; rfl
    have nz : NeZero (c.base ρ) := ⟨fun h0 => by
      have := S.sum
      rw [h0, integral_zero_measure] at this
      exact (mul_pos (Real.exp_pos _) S.pos).ne this⟩
    refine ⟨isProbabilityMeasure_tilted S.int, es ▸ hp, π, hπ.level, fun i => ?_, es ▸ c.leaf_map h S π hw⟩
    have := hπ.read i ()
    exact congrArg Prod.snd this

/-- **Averages over the masses alone.** -/
theorem Bush.average (c : Bush κ k s) (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) {n : ℕ} {l l' : Fin n} (hl : l ≠ l')
    {G : (Fin n → c.J) → ℝ} {A : ℝ} (hG : ∀ j, |G j| ≤ A) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (P × ((Fin k → X) × (Fin k → X))) × (U × U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) :
    draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) n
        (fun ω z => G (fun i => (z i).1) * F ((ω.1, (c.br (z l).1 ω.2, c.br (z l').1 ω.2)), ((z l).2, (z l').2))) =
      draws c.ν c.leafLaw n fun _ j => G j * ∫ q, F q ∂pairLaw κ s ρ H σ (c.dist (j l) (j l')) := by
  obtain ⟨r, mr, hr, -, ht⟩ := c.turned (ρ := ρ) hb hs h σ
  have M1 := h.markov (ρ := ρ)
  have M2 := h.duo_markov (ρ := ρ)
  let Fb : P × ((Fin k → X) × (Fin k → X)) → ℝ := fun q => ∫ u, F (q, u) ∂duo ρ H q
  have mFb : Measurable Fb := (mF.stronglyMeasurable.integral_kernel_prod_right' (κ := duo ρ H)).measurable
  have bFb (q) : |Fb q| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := duo ρ H q) (f := fun u => F (q, u)) (C := B) (Eventually.of_forall fun u => hF _)
    simpa using this
  have s1 : ∀ᵐ ω ∂σ.prod c.μ, ∫ z, G (fun i => (z i).1) * F ((ω.1, (c.br (z l).1 ω.2, c.br (z l').1 ω.2)), ((z l).2, (z l').2)) ∂(Measure.pi fun _ : Fin n => (c.base ρ).tilted (c.energy H ω)) =
      ∫ j, G j * Fb (ω.1, (c.br (j l) (r ω), c.br (j l') (r ω))) ∂(Measure.pi fun _ : Fin n => c.leafLaw (c.forget (r ω))) := ht.mono fun ω T => by
    obtain ⟨π, d1, d2, d3⟩ := T.leaves
    have p1 := T.prob
    have p2 := T.leaf
    let K : Kernel c.J U := Kernel.ofFunOfCountable fun j => post ρ H (ω.1, c.br j ω.2)
    have mK : IsMarkovKernel K := ⟨fun j => M1.isProbabilityMeasure _⟩
    have p3 : IsProbabilityMeasure (((c.base ρ).tilted (c.energy H ω)).map Prod.fst) := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have em : Measurable (c.energy H ω) := (c.energy_meas h).comp measurable_prodMk_left
    have ts := tilt_split (ρ := ρ) (E := c.energy H ω) em (fun j => by
      refine ((h.int (ρ := ρ) (ω.1, c.br j ω.2)).const_mul (c.w j (c.forget ω.2))).congr (Eventually.of_forall fun u => ?_)
      simp only [energy]
      rw [Real.exp_add, Real.exp_log (c.w0 _ _)]) (K := K) fun j => by
        change post ρ H (ω.1, c.br j ω.2) = _
        rw [post_apply h.meas]
        exact (tilted_shift ρ (Real.log (c.w j (c.forget ω.2))) (H (ω.1, c.br j ω.2))).symm
    have mF' : Measurable fun q : (c.J × c.J) × (U × U) => F ((ω.1, (c.br q.1.1 ω.2, c.br q.1.2 ω.2)), q.2) := by
      have e : Measurable fun q : c.J × c.J => (c.br q.1 ω.2, c.br q.2 ω.2) := measurable_of_countable _
      exact mF.comp ((measurable_const.prodMk (e.comp measurable_fst)).prodMk measurable_snd)
    have pd := pair_draw (m := ((c.base ρ).tilted (c.energy H ω)).map Prod.fst) K hl hG mF' fun q => hF _
    rw [← ts] at pd
    refine pd.trans ?_
    have e2 (j : Fin n → c.J) : ∫ u, F ((ω.1, (c.br (j l) ω.2, c.br (j l') ω.2)), u) ∂(K (j l)).prod (K (j l')) = Fb (ω.1, (c.br (j l) ω.2, c.br (j l') ω.2)) := by
      change _ = ∫ u, _ ∂duo ρ H _
      rw [h.duo_apply]; rfl
    simp only [e2]
    rw [d3, perm_draw]
    refine integral_congr_ae (Eventually.of_forall fun j => ?_)
    simp only [d2, inv π d1]
  have hp : ∀ᵐ ω ∂σ.prod c.μ, IsProbabilityMeasure (Measure.pi fun _ : Fin n => c.leafLaw (c.forget (r ω))) := ht.mono fun ω T => by
    have := T.leaf; infer_instance
  have hp' : ∀ᵐ y ∂c.ν, IsProbabilityMeasure (Measure.pi fun _ : Fin n => c.leafLaw y) := c.leaf_prob.mono fun y T => inferInstance
  have mfr : Measurable fun ω => c.forget (r ω) := c.proj.measurable.comp mr
  have A0 (j : Fin n → c.J) : 0 ≤ A := (abs_nonneg _).trans (hG j)
  have mb (i j : c.J) : Measurable fun ω : P × c.A => (ω.1, (c.br i (r ω), c.br j (r ω))) := (hr i j).measurable.snd
  have s2 := label_sum (P := σ.prod c.μ) hp (fun j => (c.draw_meas j).comp mfr) (f := fun j ω => G j * Fb (ω.1, (c.br (j l) (r ω), c.br (j l') (r ω))))
    (fun j => (mFb.comp (mb _ _)).const_mul _) (B := A * B) fun j ω => by
      rw [abs_mul]; exact mul_le_mul (hG j) (bFb _) (abs_nonneg _) (A0 j)
  have bq (d : ℕ) : |∫ q, F q ∂pairLaw κ s ρ H σ d| ≤ B := by
    have := h.pair_prob (ρ := ρ) (σ := σ) hb hs d
    have := norm_integral_le_of_norm_le_const (μ := pairLaw κ s ρ H σ d) (f := F) (C := B) (Eventually.of_forall hF)
    simpa using this
  have s3 := label_sum (P := c.ν) hp' (fun j => c.draw_meas j) (f := fun j _ => G j * ∫ q, F q ∂pairLaw κ s ρ H σ (c.dist (j l) (j l')))
    (fun j => measurable_const) (B := A * B) fun j ω => by
      rw [abs_mul]; exact mul_le_mul (hG j) (bq _) (abs_nonneg _) (A0 j)
  rw [draws, draws, integral_congr_ae s1, s2, s3]
  refine tsum_congr fun j => ?_
  have L := (h.tame (ρ := ρ)).lanes hb hs (c.dist (j l) (j l'))
  set W : c.B → ℝ := fun y => (Measure.pi fun _ : Fin n => c.leafLaw y).real {j} with hW
  have mW : Measurable W := (c.draw_meas j).ennreal_toReal
  have mg : Measurable fun z : c.B × (P × ((Fin k → X) × (Fin k → X))) => W z.1 * (G j * Fb z.2) := (mW.comp measurable_fst).mul ((mFb.comp measurable_snd).const_mul _)
  have t := hr (j l) (j l')
  have e1 := integral_map (μ := σ.prod c.μ) t.measurable.aemeasurable mg.aestronglyMeasurable
  rw [t.map_eq] at e1
  refine e1.symm.trans ?_
  rw [integral_prod_mul W fun q => G j * Fb q, integral_const_mul, integral_mul_const]
  congr 2
  have ii : Integrable F ((σ ⊗ₘ lanes κ k s (pool ρ H) (c.dist (j l) (j l'))) ⊗ₘ duo ρ H) := Integrable.of_bound mF.aestronglyMeasurable B (Eventually.of_forall hF)
  rw [pairLaw, Measure.integral_compProd ii]
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.turned
#print axioms Projection.Gibbs.Bush.average
