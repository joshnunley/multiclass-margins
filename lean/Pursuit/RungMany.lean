import Pursuit.RungTest
import Pursuit.CropSplit
/-! **A test of one row with the states of all replicas.** The function of the states can involve all
replicas. The inputs of the row are used at two of them. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

namespace Rung
variable {ι : Type} [Fintype ι] {k : ℕ} {Y₁ Y₂ : Type} [MeasurableSpace Y₁] [MeasurableSpace Y₂] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] {A : ι → Prop} [DecidablePred A] (R : Rung ι k Y₁ Y₂ U κ A)
  {P₀ : Type} [MeasurableSpace P₀] {p₁ : P₀ → Y₁} {p₂ : P₀ → Y₂}
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure P₀} [IsProbabilityMeasure σ]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {σ₁ : Measure Y₁} {σ₂ : Measure Y₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]

/-- **The second version of the row separates.** -/
theorem split_all (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hs : ∀ i, 0 < s i) (hp : MeasurePreserving (fun p => (p₁ p, p₂ p)) σ (σ₁.prod σ₂)) {n : ℕ} (l l' : Fin n)
    {G : (Fin n → c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (Fin n → U) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) {g : Y₂ → (κ → ℝ) → (κ → ℝ) → ℝ} (mg : Measurable fun q : Y₂ × ((κ → ℝ) × (κ → ℝ)) => g q.1 q.2.1 q.2.2)
    {C₃ : ℝ} (hg : ∀ y x x', |g y x x'| ≤ C₃) :
    draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.still p₁ p₂) ω)) n
        (fun ω z => G (fun i => (z i).1) * (F (fun i => (z i).2) * g (p₂ ω.1.1) (fun α => pair (R.a α) (marks c ω (z l).1)) fun α => pair (R.a α) (marks c ω (z l').1))) =
      draws ((σ.prod (gauss ι)).prod c.μ) (fun ω => (c.base ρ).tilted (c.energy (R.still p₁ p₂) ω)) n
        fun _ z => (G (fun i => (z i).1) * R.mean σ₂ s g (c.dist (z l).1 (z l').1)) * F fun i => (z i).2 := by
  obtain ⟨y₀⟩ := σ₂.nonempty_of_neZero
  have hb₁ := mute_light A (ι := ι) R.C0
  have hb₂ := mute_light (fun i => ¬A i) (ι := ι) (le_refl (0:ℝ))
  have hπ : MeasurePreserving (fun x => (mute A 0 x, mute (fun i => ¬A i) 0 x)) (gauss ι) ((part A).prod (part fun i => ¬A i)) := mute_split A 0 _
  have hu : MeasurePreserving (fun p : P₀ × (ι → ℝ) => ((p₁ p.1, mute A 0 p.2), (p₂ p.1, mute (fun i => ¬A i) 0 p.2))) (σ.prod (gauss ι))
      ((σ₁.prod (part A)).prod (σ₂.prod (part fun i => ¬A i))) := two_splits hp hπ
  have L1 := R.core_load
  have T2 := R.bar_tame
  have ms : Measurable (Function.uncurry (R.still p₁ p₂)) := by
    have e : R.still p₁ p₂ = fun z u => R.rest p₁ z u + R.f (p₂ z.1.1) (R.feed z.1.2 z.2) := funext fun z => funext fun u => R.still_eq z u
    rw [e]
    exact (R.rest_meas m₁).add ((R.f_meas.comp ((m₂.comp measurable_fst.fst).prodMk R.feed_meas)).comp measurable_fst)
  have ld : Load (fun y => R.C * mass1 y) (fun p : P₀ × (ι → ℝ) => (R.e + R.C * mass1 p.2) + R.b) (R.still p₁ p₂) := by
    refine ⟨ms, fun p x u => ?_⟩
    rw [R.still_eq]
    have a := (R.rest_load m₁).grow p x u
    have b := R.f_le (p₂ p.1) fun α => pair (R.a α) (Fin.cons p.2 x)
    refine (abs_add_le _ _).trans ((add_le_add a b).trans (le_of_eq (by ring)))
  have hb := mass1_light (ι := ι) R.C0
  let F' : ((P₀ × (ι → ℝ)) × (Fin n → Fin k → ι → ℝ)) × (Fin n → U) → ℝ := fun q => F q.2 * g (p₂ q.1.1.1) (R.feed q.1.1.2 (q.1.2 l)) (R.feed q.1.1.2 (q.1.2 l'))
  have mf2 {Q : Type} [MeasurableSpace Q] : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (R.feed q.1.2 q.2.1, R.feed q.1.2 q.2.2) := by
    have a := (R.feed_meas (Q := Q)).comp (measurable_fst.prodMk measurable_snd.fst : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (q.1, q.2.1))
    have b := (R.feed_meas (Q := Q)).comp (measurable_fst.prodMk measurable_snd.snd : Measurable fun q : (Q × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) => (q.1, q.2.2))
    exact a.prodMk b
  let f₂ : (Y₂ × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ)) → ℝ := fun q => g q.1.1 (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2)
  have mf₂ : Measurable f₂ := mg.comp (measurable_fst.fst.prodMk mf2)
  have two {Q : Type} [MeasurableSpace Q] : Measurable fun q : Q × (Fin n → Fin k → ι → ℝ) => (q.1, (q.2 l, q.2 l')) :=
    measurable_fst.prodMk (((measurable_pi_apply l).comp measurable_snd).prodMk ((measurable_pi_apply l').comp measurable_snd))
  have mF' : Measurable F' := by
    have a : Measurable fun q : ((P₀ × (ι → ℝ)) × ((Fin k → ι → ℝ) × (Fin k → ι → ℝ))) => g (p₂ q.1.1) (R.feed q.1.2 q.2.1) (R.feed q.1.2 q.2.2) := mg.comp ((m₂.comp measurable_fst.fst).prodMk mf2)
    have b := a.comp (two (Q := P₀ × (ι → ℝ)))
    exact (mF.comp measurable_snd).mul (b.comp measurable_fst)
  have C20 : 0 ≤ C₂ := by
    obtain ⟨u⟩ := ρ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hF fun _ => u)
  have C30 : 0 ≤ C₃ := (abs_nonneg _).trans (hg y₀ 0 0)
  have bF' (q) : |F' q| ≤ C₂ * C₃ := by
    change |_ * _| ≤ _
    rw [abs_mul]; exact mul_le_mul (hF _) (hg _ _ _) (abs_nonneg _) C20
  have mb (d : ℕ) : |R.mean σ₂ s g d| ≤ C₃ := R.mean_le hs hg d
  have A1 := c.average_all (ρ := ρ) (σ := σ.prod (gauss ι)) hb hs ld hG inv mF' bF'
  have A2 := c.average_all (ρ := ρ) (σ := σ.prod (gauss ι)) hb hs ld (G := fun j => G j * R.mean σ₂ s g (c.dist (j l) (j l'))) (A := C₁ * C₃)
    (fun j => by rw [abs_mul]; exact mul_le_mul (hG j) (mb _) (abs_nonneg _) ((abs_nonneg _).trans (hG j)))
    (fun π hπ j => by simp only [inv π hπ j, hπ]) (F := fun q => F q.2) (mF.comp measurable_snd) fun q => hF q.2
  refine A1.trans (Eq.trans ?_ A2.symm)
  congr 1
  funext _ j
  rw [mul_assoc]
  congr 1
  have p1 := crop_product (ρ := ρ) hb₁ hb₂ hs hπ hu L1 T2 ms (fun i => c.path (j i)) (F := fun q => F q.2) (mF.comp measurable_snd) (fun q => hF q.2) (f := fun q => f₂ (q.1, (q.2 l, q.2 l'))) (mf₂.comp two)
  have p2 := crop_product (ρ := ρ) hb₁ hb₂ hs hπ hu L1 T2 ms (fun i => c.path (j i)) (F := fun q => F q.2) (mF.comp measurable_snd) (fun q => hF q.2) (f := fun _ => 1) measurable_const
  have K2 := T2.grove hb₂ hs
  have K2' : IsMarkovKernel ((grove (part fun i => ¬A i) k s R.bar).map (pick fun i => c.path (j i))) := Kernel.IsMarkovKernel.map _ (pick_meas _)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at p2
  rw [c.two_in hb₂ hs (measurePreserving_snd.comp hπ) T2 j l l' mf₂] at p1
  have e : F' = fun q => F q.2 * f₂ ((halves (mute A 0) (mute (fun i => ¬A i) 0) (fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) q.1).2.1,
      ((halves (mute A 0) (mute (fun i => ¬A i) 0) (fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) q.1).2.2 l,
        (halves (mute A 0) (mute (fun i => ¬A i) 0) (fun p : P₀ × (ι → ℝ) => (p₁ p.1, mute A 0 p.2)) (fun p => (p₂ p.1, mute (fun i => ¬A i) 0 p.2)) q.1).2.2 l')) := funext fun q => by
    simp only [F', f₂, halves, R.feed_mute]
  rw [e]
  refine p1.trans ?_
  rw [mul_comm]
  exact congrArg₂ (· * ·) rfl p2.symm

/-- **The test of one row.** -/
theorem row_all (m₁ : Measurable p₁) (m₂ : Measurable p₂) (hd : ∀ j, c.dist j j = k) (hs : ∀ i, 0 < s i) (hp : MeasurePreserving (fun p => (p₁ p, p₂ p)) σ (σ₁.prod σ₂)) {n : ℕ} (l l' : Fin n)
    {G : (Fin n → c.J) → ℝ} {C₁ : ℝ} (hG : ∀ j, |G j| ≤ C₁) (inv : ∀ π : Equiv.Perm c.J, (∀ i j, c.dist (π i) (π j) = c.dist i j) → ∀ j, G (fun i => π (j i)) = G j)
    {F : (Fin n → U) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) (g₁ g₂ : Gauge Y₂ κ) :
    |R.live_av c ρ σ p₁ p₂ n (fun ω z => G (fun i => (z i).1) * F (fun i => (z i).2) *
        (g₁.q (p₂ ω.1.1) (fun α => pair (R.t α (z l).2) (marks c ω (z l).1)) * g₂.q (p₂ ω.1.1) fun α => pair (R.t α (z l').2) (marks c ω (z l').1))) -
      R.live_av c ρ σ p₁ p₂ n fun _ z => G (fun i => (z i).1) * F (fun i => (z i).2) * R.mean σ₂ s (fun y x x' => g₁.q y x * g₂.q y x') (c.dist (z l).1 (z l').1)| ≤
      16 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * (Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1)))) := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := base_ne c (ρ := ρ)
  let B := R.blend c hW ρ m₁ m₂
  have hE : B.Even := R.blend_even c hW m₁ m₂ hd
  set D := Real.exp (8 * R.b) * R.live_av c ρ σ p₁ p₂ 2 fun _ z => R.miss c (z 0) (z 1) with hDd
  have hD : ∀ θ ∈ Icc 0 (Real.pi / 2), B.off θ ≤ D := fun θ _ => R.off_le c hW m₁ m₂ θ
  have D0 : 0 ≤ D := (B.off_nonneg 0).trans (R.off_le c hW m₁ m₂ 0)
  obtain ⟨u⟩ := ρ.nonempty_of_neZero
  obtain ⟨j⟩ : Nonempty c.J := inferInstance
  have C10 : 0 ≤ C₁ := (abs_nonneg _).trans (hG fun _ => j)
  have C20 : 0 ≤ C₂ := (abs_nonneg _).trans (hF fun _ => u)
  let M : ℕ → ℝ := R.mean σ₂ s fun y x x' => g₁.q y x * g₂.q y x'
  have hg (y x x') : |g₁.q y x * g₂.q y x'| ≤ 1 := by
    rw [abs_mul]
    have := mul_le_mul (g₁.q_le y x) (g₂.q_le y x') (abs_nonneg _) (by norm_num)
    linarith
  have hM (d) : |M d| ≤ 1 := R.mean_le hs hg d
  let Φ : (Fin n → c.J × U) → ℝ := fun z => G (fun i => (z i).1) * F fun i => (z i).2
  have mG : Measurable fun z : Fin n → c.J × U => G fun i => (z i).1 := (measurable_of_countable G).comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)
  have mΦ : Measurable Φ := mG.mul (mF.comp (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd))
  have bΦ (z) : |Φ z| ≤ C₁ * C₂ := by
    change |_ * _| ≤ _
    rw [abs_mul]; exact mul_le_mul (hG _) (hF _) (abs_nonneg _) C10
  have mm : Measurable fun z : Fin n → c.J × U => M (c.dist (z l).1 (z l').1) :=
    (measurable_of_countable fun q : c.J × c.J => M (c.dist q.1 q.2)).comp ((measurable_pi_apply l).fst.prodMk (measurable_pi_apply l').fst)
  have bM (z : Fin n → c.J × U) : |Φ z * M (c.dist (z l).1 (z l').1)| ≤ C₁ * C₂ := by
    rw [abs_mul]; exact (mul_le_mul (bΦ z) (hM _) (abs_nonneg _) (mul_nonneg C10 C20)).trans (mul_one _).le
  have h12 : (0:ℝ) ≤ Real.pi / 2 := by positivity
  have t1 := Test.two_near hE (R.test c hW (ρ := ρ) m₁ m₂ g₁) (R.test c hW (ρ := ρ) m₁ m₂ g₂) l l' mΦ bΦ h12 hD
  have t2 := hE.level_near (Ψ := fun z => Φ z * M (c.dist (z l).1 (z l').1)) (mΦ.mul mm) bM h12 hD
  have mid : (B.at' (Real.pi / 2)).av n (fun ω z => Φ z * ((R.test c hW (ρ := ρ) m₁ m₂ g₁).at' (Real.pi / 2) ω (z l) * (R.test c hW (ρ := ρ) m₁ m₂ g₂).at' (Real.pi / 2) ω (z l'))) =
      B.level (fun z => Φ z * M (c.dist (z l).1 (z l').1)) (Real.pi / 2) := by
    have sp := R.split_all c (ρ := ρ) m₁ m₂ hs hp l l' hG inv mF hF (g := fun y x x' => g₁.q y x * g₂.q y x')
      ((g₁.q_meas.comp (measurable_fst.prodMk measurable_snd.fst)).mul (g₂.q_meas.comp (measurable_fst.prodMk measurable_snd.snd))) hg
    rw [Blend.level, R.blend_top c hW m₁ m₂, R.blend_top c hW m₁ m₂]
    have x (ω : (P₀ × (ι → ℝ)) × c.A) (z : c.J × U) : B.X (Real.pi / 2) ω z = fun α => pair (R.a α) (marks c ω z.1) := funext fun α => by
      rw [R.blend_X, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
    refine Eq.trans ?_ (sp.trans ?_)
    · congr 1
      funext ω z
      change Φ z * (g₁.q (p₂ ω.1.1) (B.X (Real.pi / 2) ω (z l)) * g₂.q (p₂ ω.1.1) (B.X (Real.pi / 2) ω (z l'))) = _
      rw [x, x, mul_assoc]
    · congr 1
      funext ω z
      change G _ * M _ * F _ = G _ * F _ * M _
      ring
  have low : (B.at' 0).av n (fun ω z => Φ z * ((R.test c hW (ρ := ρ) m₁ m₂ g₁).at' 0 ω (z l) * (R.test c hW (ρ := ρ) m₁ m₂ g₂).at' 0 ω (z l'))) =
      R.live_av c ρ σ p₁ p₂ n fun ω z => G (fun i => (z i).1) * F (fun i => (z i).2) *
        (g₁.q (p₂ ω.1.1) (fun α => pair (R.t α (z l).2) (marks c ω (z l).1)) * g₂.q (p₂ ω.1.1) fun α => pair (R.t α (z l').2) (marks c ω (z l').1)) := by
    rw [R.blend_av c hW m₁ m₂]
    have x (ω : (P₀ × (ι → ℝ)) × c.A) (z : c.J × U) : B.X 0 ω z = fun α => pair (R.t α z.2) (marks c ω z.1) := funext fun α => by
      rw [R.blend_X, Real.sin_zero, Real.cos_zero]; ring
    congr 1
    funext ω z
    change Φ z * (g₁.q (p₂ ω.1.1) (B.X 0 ω (z l)) * g₂.q (p₂ ω.1.1) (B.X 0 ω (z l'))) = _
    rw [x, x]
  have low' : B.level (fun z => Φ z * M (c.dist (z l).1 (z l').1)) 0 = R.live_av c ρ σ p₁ p₂ n fun _ z => G (fun i => (z i).1) * F (fun i => (z i).2) * M (c.dist (z l).1 (z l').1) := by
    rw [Blend.level, R.blend_av c hW m₁ m₂]
  rw [mid, low] at t1
  rw [low'] at t2
  rw [sub_zero] at t1 t2
  have cost : (R.test c hW (ρ := ρ) m₁ m₂ g₁).cost (R.test c hW (ρ := ρ) m₁ m₂ g₂) = R.price g₁ g₂ := rfl
  rw [cost] at t1
  have L2 : B.L ^ 2 ≤ R.price g₁ g₂ := by
    have r1 := g₁.R0
    have r2 := g₂.R0
    exact pow_le_pow_left₀ B.L0 (by change R.L ≤ _; nlinarith [sq_nonneg g₁.R, sq_nonneg g₂.R]) 2
  have P0 : 0 ≤ R.price g₁ g₂ := (sq_nonneg _).trans L2
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have N0 : (0:ℝ) ≤ 4 * n * (n + 1) := by positivity
  have pi4 : Real.pi / 2 ≤ 2 := by linarith [Real.pi_le_four]
  have k0 : 0 ≤ C₁ * C₂ * (R.price g₁ g₂ * D) := mul_nonneg (mul_nonneg C10 C20) (mul_nonneg P0 D0)
  have b1 : 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * (Real.pi / 2) ≤ 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * 2 :=
    mul_le_mul_of_nonneg_left pi4 (mul_nonneg N0 k0)
  have b2 : 4 * n * (n + 1) * (C₁ * C₂ * (B.L ^ 2 * D)) * (Real.pi / 2) ≤ 4 * n * (n + 1) * (C₁ * C₂ * (R.price g₁ g₂ * D)) * 2 := by
    refine mul_le_mul ?_ pi4 h12 (mul_nonneg N0 k0)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right L2 D0) (mul_nonneg C10 C20)) N0
  have q1 := abs_le.mp (t1.trans b1)
  have q2 := abs_le.mp (t2.trans b2)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith [q1.2, q2.1]
  · linarith [q1.1, q2.2]
end Rung
end Projection.Gibbs
#print axioms Projection.Gibbs.Rung.split_all
#print axioms Projection.Gibbs.Rung.row_all
