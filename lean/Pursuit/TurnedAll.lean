import Pursuit.PairSplit
/-! **Averages of the marks and the states of all draws.** This is the version of the averages over drawn
leaves for functions that use the states of all draws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color

section crowd
variable {A J U : Type} [MeasurableSpace A] [MeasurableSpace J] [MeasurableSpace U]
/-- Independent states at several points. -/
def crowd (K : Kernel A U) [IsMarkovKernel K] (n : ℕ) : Kernel (Fin n → A) (Fin n → U) where
  toFun q := Measure.pi fun i => K (q i)
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi fun t ht => ?_
    obtain ⟨t, h, rfl⟩ := ht
    simp_rw [Measure.pi_pi]
    exact Finset.measurable_fun_prod _ fun i _ => (K.measurable_coe (h i (mem_univ i))).comp (measurable_pi_apply i)

theorem crowd_apply (K : Kernel A U) [IsMarkovKernel K] {n : ℕ} (q : Fin n → A) : crowd K n q = Measure.pi fun i => K (q i) := rfl

instance crowd_markov (K : Kernel A U) [IsMarkovKernel K] (n : ℕ) : IsMarkovKernel (crowd K n) := ⟨fun q => by rw [crowd_apply]; infer_instance⟩

variable [MeasurableSingletonClass J] [Countable J]
/-- **An average with all states.** -/
theorem all_draw {m : Measure J} [IsProbabilityMeasure m] (κ : Kernel J U) [IsMarkovKernel κ] {n : ℕ} {F : (Fin n → J) × (Fin n → U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) :
    ∫ z, F (fun i => (z i).1, fun i => (z i).2) ∂(Measure.pi fun _ : Fin n => m ⊗ₘ κ) = ∫ j, ∫ u, F (j, u) ∂states κ n j ∂(Measure.pi fun _ : Fin n => m) := by
  have mt : Measurable fun z : Fin n → J × U => F (fun i => (z i).1, fun i => (z i).2) :=
    mF.comp ((measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd))
  have p := pi_split (m := m) κ n
  have i : Integrable F ((Measure.pi fun _ : Fin n => m) ⊗ₘ states κ n) := Integrable.of_bound mF.aestronglyMeasurable B (Eventually.of_forall hF)
  rw [← p.map_eq, integral_map p.measurable.aemeasurable mt.aestronglyMeasurable]
  exact Measure.integral_compProd i
end crowd

variable {X P U : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] {κ : Measure X} {b : X → ℝ} {k : ℕ} {s : Fin k → ℝ}
  {ρ : Measure U} [IsProbabilityMeasure ρ] {H : P × (Fin k → X) → U → ℝ} {a : P → ℝ}

/-- The points at which the states of several branches are drawn. -/
def spots {n : ℕ} (q : P × (Fin n → Fin k → X)) (i : Fin n) : P × (Fin k → X) := (q.1, q.2 i)

theorem spots_meas {n : ℕ} : Measurable (spots (X := X) (P := P) (k := k) (n := n)) :=
  measurable_pi_lambda _ fun i => measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)

variable [IsProbabilityMeasure κ] {σ : Measure P} [IsProbabilityMeasure σ]

/-- The common data and the marks along several branches. -/
abbrev boughs (κ : Measure X) [IsProbabilityMeasure κ] (s : Fin k → ℝ) (f : P × (Fin k → X) → ℝ) (σ : Measure P) {n : ℕ} (e : Fin n → Fin k → ℕ) : Measure (P × (Fin n → Fin k → X)) :=
  σ ⊗ₘ (grove κ k s f).map (pick e)

/-- The mean of a function of the common data, the marks along several branches and the states. -/
def crop (κ : Measure X) [IsProbabilityMeasure κ] (s : Fin k → ℝ) (ρ : Measure U) [IsProbabilityMeasure ρ] (H : P × (Fin k → X) → U → ℝ) (σ : Measure P) {n : ℕ} (e : Fin n → Fin k → ℕ)
    (F : (P × (Fin n → Fin k → X)) × (Fin n → U) → ℝ) : ℝ :=
  ∫ q, ∫ u, F (q, u) ∂(Measure.pi fun i => post ρ H (q.1, q.2 i)) ∂boughs κ s (pool ρ H) σ e

theorem Load.inner (h : Load b a H) {n : ℕ} {F : (P × (Fin n → Fin k → X)) × (Fin n → U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) :
    (Measurable fun q : P × (Fin n → Fin k → X) => ∫ u, F (q, u) ∂(Measure.pi fun i => post ρ H (q.1, q.2 i))) ∧
      ∀ q : P × (Fin n → Fin k → X), |∫ u, F (q, u) ∂(Measure.pi fun i => post ρ H (q.1, q.2 i))| ≤ B := by
  have M1 := h.markov (ρ := ρ)
  let K : Kernel (P × (Fin n → Fin k → X)) (Fin n → U) := (crowd (post ρ H) n).comap spots spots_meas
  refine ⟨(mF.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable, fun q => ?_⟩
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun i => post ρ H (q.1, q.2 i)) (f := fun u => F (q, u)) (C := B) (Eventually.of_forall fun u => hF _)
  simpa using this

/-- **Averages over the masses alone, for functions of all states.** -/
theorem Bush.average_all (c : Bush κ k s) (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) {n : ℕ}
    {G : (Fin n → c.J) → ℝ} {A : ℝ} (hG : ∀ j, |G j| ≤ A) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (P × (Fin n → Fin k → X)) × (Fin n → U) → ℝ} (mF : Measurable F) {B : ℝ} (hF : ∀ q, |F q| ≤ B) :
    draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) n
        (fun ω z => G (fun i => (z i).1) * F ((ω.1, fun i => c.br (z i).1 ω.2), fun i => (z i).2)) =
      draws c.ν c.leafLaw n fun _ j => G j * crop κ s ρ H σ (fun i => c.path (j i)) F := by
  obtain ⟨r, mr, -, hr, ht⟩ := c.turned (ρ := ρ) hb hs h σ
  have M1 := h.markov (ρ := ρ)
  have L := (h.tame (ρ := ρ)).grove hb hs
  have L' : IsMarkovKernel ((grove κ k s (pool ρ H)).map (pick c.path)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  let Fb : P × (Fin n → Fin k → X) → ℝ := fun q => ∫ u, F (q, u) ∂(Measure.pi fun i => post ρ H (q.1, q.2 i))
  obtain ⟨mFb, bFb⟩ : Measurable Fb ∧ ∀ q, |Fb q| ≤ B := h.inner mF hF
  have s1 : ∀ᵐ ω ∂σ.prod c.μ, ∫ z, G (fun i => (z i).1) * F ((ω.1, fun i => c.br (z i).1 ω.2), fun i => (z i).2) ∂(Measure.pi fun _ : Fin n => (c.base ρ).tilted (c.energy H ω)) =
      ∫ j, G j * Fb (ω.1, fun i => c.br (j i) (r ω)) ∂(Measure.pi fun _ : Fin n => c.leafLaw (c.forget (r ω))) := ht.mono fun ω T => by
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
    have mF' : Measurable fun q : (Fin n → c.J) × (Fin n → U) => G q.1 * F ((ω.1, fun i => c.br (q.1 i) ω.2), q.2) := by
      have e : Measurable fun (j : Fin n → c.J) i => c.br (j i) ω.2 := measurable_of_countable _
      exact ((measurable_of_countable G).comp measurable_fst).mul (mF.comp ((measurable_const.prodMk (e.comp measurable_fst)).prodMk measurable_snd))
    have pd := all_draw (m := ((c.base ρ).tilted (c.energy H ω)).map Prod.fst) K mF' (B := A * B) fun q => by
      rw [abs_mul]; exact mul_le_mul (hG _) (hF _) (abs_nonneg _) ((abs_nonneg _).trans (hG q.1))
    rw [← ts] at pd
    refine pd.trans ?_
    have e2 (j : Fin n → c.J) : ∫ u, G j * F ((ω.1, fun i => c.br (j i) ω.2), u) ∂states K n j = G j * Fb (ω.1, fun i => c.br (j i) ω.2) := by
      rw [integral_const_mul]; rfl
    simp only [e2]
    rw [d3, perm_draw]
    refine integral_congr_ae (Eventually.of_forall fun j => ?_)
    simp only [d2, inv π d1]
  have hp : ∀ᵐ ω ∂σ.prod c.μ, IsProbabilityMeasure (Measure.pi fun _ : Fin n => c.leafLaw (c.forget (r ω))) := ht.mono fun ω T => by
    have := T.leaf; infer_instance
  have hp' : ∀ᵐ y ∂c.ν, IsProbabilityMeasure (Measure.pi fun _ : Fin n => c.leafLaw y) := c.leaf_prob.mono fun y T => inferInstance
  have mfr : Measurable fun ω => c.forget (r ω) := c.proj.measurable.comp mr
  have A0 (j : Fin n → c.J) : 0 ≤ A := (abs_nonneg _).trans (hG j)
  have mb (j : Fin n → c.J) : Measurable fun ω : P × c.A => (ω.1, fun i => c.br (j i) (r ω)) := measurable_fst.prodMk (measurable_pi_lambda _ fun i => (c.brm (j i)).comp mr)
  have s2 := label_sum (P := σ.prod c.μ) hp (fun j => (c.draw_meas j).comp mfr) (f := fun j ω => G j * Fb (ω.1, fun i => c.br (j i) (r ω)))
    (fun j => (mFb.comp (mb j)).const_mul _) (B := A * B) fun j ω => by
      rw [abs_mul]; exact mul_le_mul (hG j) (bFb _) (abs_nonneg _) (A0 j)
  have pe (e : Fin n → Fin k → ℕ) : IsProbabilityMeasure (boughs κ s (pool ρ H) σ e) := by
    have : IsMarkovKernel ((grove κ k s (pool ρ H)).map (pick e)) := Kernel.IsMarkovKernel.map _ (pick_meas _)
    unfold boughs; infer_instance
  have bq (e : Fin n → Fin k → ℕ) : |crop κ s ρ H σ e F| ≤ B := by
    have := pe e
    have := norm_integral_le_of_norm_le_const (μ := boughs κ s (pool ρ H) σ e) (f := Fb) (C := B) (Eventually.of_forall bFb)
    rw [probReal_univ, mul_one] at this
    exact this
  have s3 := label_sum (P := c.ν) hp' (fun j => c.draw_meas j) (f := fun j _ => G j * crop κ s ρ H σ (fun i => c.path (j i)) F)
    (fun j => measurable_const) (B := A * B) fun j ω => by
      rw [abs_mul]; exact mul_le_mul (hG j) (bq _) (abs_nonneg _) (A0 j)
  rw [draws, draws, integral_congr_ae s1, s2, s3]
  refine tsum_congr fun j => ?_
  set W : c.B → ℝ := fun y => (Measure.pi fun _ : Fin n => c.leafLaw y).real {j} with hW
  have mW : Measurable W := (c.draw_meas j).ennreal_toReal
  let T : P × (c.J → Fin k → X) → P × (Fin n → Fin k → X) := fun q => (q.1, fun i => q.2 (j i))
  have mT : Measurable T := measurable_fst.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply (j i)).comp measurable_snd)
  have mg : Measurable fun z : c.B × (P × (c.J → Fin k → X)) => W z.1 * (G j * Fb (T z.2)) := (mW.comp measurable_fst).mul ((mFb.comp (mT.comp measurable_snd)).const_mul _)
  have e1 := integral_map (μ := σ.prod c.μ) hr.measurable.aemeasurable mg.aestronglyMeasurable
  rw [hr.map_eq] at e1
  refine e1.symm.trans ?_
  rw [integral_prod_mul W fun q => G j * Fb (T q), integral_const_mul, integral_mul_const]
  congr 2
  have tm : (σ ⊗ₘ (grove κ k s (pool ρ H)).map (pick c.path)).map T = boughs κ s (pool ρ H) σ fun i => c.path (j i) := by
    refine Measure.ext fun S hS => ?_
    have : IsMarkovKernel ((grove κ k s (pool ρ H)).map (pick fun i => c.path (j i))) := Kernel.IsMarkovKernel.map _ (pick_meas _)
    rw [Measure.map_apply mT hS, Measure.compProd_apply (mT hS), Measure.compProd_apply hS]
    refine lintegral_congr fun p => ?_
    rw [Kernel.map_apply _ (pick_meas _), Kernel.map_apply _ (pick_meas _), Measure.map_apply (pick_meas _) (measurable_prodMk_left (mT hS)), Measure.map_apply (pick_meas _) (measurable_prodMk_left hS)]
    rfl
  have e3 := integral_map (μ := σ ⊗ₘ (grove κ k s (pool ρ H)).map (pick c.path)) mT.aemeasurable mFb.aestronglyMeasurable
  rw [tm] at e3
  exact e3.symm

/-- **The marks along two of the leaves.** -/
theorem Bush.two_of (c : Bush κ k s) (hb : Light κ b) (hs : ∀ i, 0 < s i) {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) (i j : c.J) (p : P) :
    MeasurePreserving (fun m : (Fin k → ℕ) → Fin k → X => (m (c.path i), m (c.path j))) (grove κ k s f p) (lanes κ k s f (c.dist i j) p) := by
  obtain ⟨d, -, -, -, -, -, -, -, -, h9⟩ := c.run hb hf
  have L := hf.lanes hb hs (c.dist i j)
  have G := hf.grove hb hs
  have G' : IsProbabilityMeasure ((grove κ k s f p).map (pick c.path)) := Measure.isProbabilityMeasure_map (pick_meas _).aemeasurable
  have x1 := measurePreserving_snd.comp (h9.1.two p i j)
  have x2 := measurePreserving_snd.comp (h9.2 p)
  have m : Measurable fun m : (Fin k → ℕ) → Fin k → X => (m (c.path i), m (c.path j)) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have m' : Measurable fun m : c.J → Fin k → X => (m i, m j) := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  refine ⟨m, ?_⟩
  rw [← x1.map_eq]
  have e : (grove κ k s f p).map (fun m : (Fin k → ℕ) → Fin k → X => (m (c.path i), m (c.path j))) = ((grove κ k s f p).map (pick c.path)).map fun m => (m i, m j) := by
    rw [Measure.map_map m' (pick_meas _)]; rfl
  rw [e, ← x2.map_eq, Measure.map_map m' x2.measurable]
  rfl
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.average_all
#print axioms Projection.Gibbs.Bush.two_of
