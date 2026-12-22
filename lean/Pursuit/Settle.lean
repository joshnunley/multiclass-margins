import Pursuit.March
import Pursuit.PriceCompact
/-! **The limit of the overlaps and of the response of a row.** Along a subsequence the overlaps follow
one increasing path. The covariance of the inputs of a row then stays close to a path on the tree,
and the mean products of the first derivatives converge to an increasing path. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

/-- Averages are linear. -/
theorem Scene.av_sum {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
    (S : Scene r s M N X Y J) (E : Finset (Fin M)) (n : ℕ) {A : Type} (I : Finset A) (c : A → ℝ) {Φ : A → ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ}
    (h : ∀ a, Measurable (Function.uncurry (Φ a)) ∧ ∃ K, ∀ ω z, |Φ a ω z| ≤ K) : S.av E n (fun ω z => ∑ a ∈ I, c a * Φ a ω z) = ∑ a ∈ I, c a * S.av E n (Φ a) := by
  obtain ⟨Q, hQ, j⟩ := S.joint E n
  choose m K hK using h
  have i (a : A) : Integrable (fun p => Φ a p.1 p.2) Q := Integrable.of_bound (m a).aestronglyMeasurable (K a) (Eventually.of_forall fun p => hK a _ _)
  rw [j (fun ω z => ∑ a ∈ I, c a * Φ a ω z) (Finset.measurable_fun_sum _ fun a _ => (m a).const_mul (c a)) ⟨∑ a ∈ I, |c a| * K a, fun ω z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hK a _ _) (abs_nonneg _))⟩, integral_finsetSum _ fun a _ => (i a).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, j _ (m a) ⟨K a, hK a⟩]

/-- Averages are monotone. -/
theorem Scene.av_mono {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
    (S : Scene r s M N X Y J) (E : Finset (Fin M)) (n : ℕ) {Φ Ψ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A → (Fin n → S.c.J × St N r) → ℝ}
    (h : Measurable (Function.uncurry Φ) ∧ ∃ K, ∀ ω z, |Φ ω z| ≤ K) (h' : Measurable (Function.uncurry Ψ) ∧ ∃ K, ∀ ω z, |Ψ ω z| ≤ K) (le : ∀ ω z, Φ ω z ≤ Ψ ω z) : S.av E n Φ ≤ S.av E n Ψ := by
  obtain ⟨Q, hQ, j⟩ := S.joint E n
  obtain ⟨m, K, hK⟩ := h
  obtain ⟨m', K', hK'⟩ := h'
  rw [j _ m ⟨K, hK⟩, j _ m' ⟨K', hK'⟩]
  exact integral_mono (Integrable.of_bound m.aestronglyMeasurable K (Eventually.of_forall fun p => hK _ _)) (Integrable.of_bound m'.aestronglyMeasurable K' (Eventually.of_forall fun p => hK' _ _)) fun p => le _ _

namespace March
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : March r X Y)

/-- The covariance path of the inputs of a row. -/
def mid (q : ℝ → Mat r) (x : ℝ) : Mat r := Real.sin T.θ ^ 2 • q x + Real.cos T.θ ^ 2 • T.β x

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- The terms that appear in averages. -/
theorem term_ok (n : ℕ) {m : ℕ} {F : (Fin m × Fin m → Mat r) → ℝ} (cF : Continuous F) (g : ℝ →ᵇ ℝ) {i₀ j₀ i j : Fin m} (h₀ : i₀ ≠ j₀) (hij : i ≠ j) {u : ℕ → ℝ} {C : ℝ} (hu : ∀ d ≤ T.k n, |u d| ≤ C) :
    Measurable (Function.uncurry fun (_ : ((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) (z : Fin m → (T.S n).c.J × St (T.D n) r) => g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) * u (T.gen n z i j)) ∧
      ∃ K, ∀ (_ : ((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) (z : Fin m → (T.S n).c.J × St (T.D n) r), |g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) * u (T.gen n z i j)| ≤ K := by
  obtain ⟨G, hG⟩ := exists_soft (r := r) cF
  let H : (Fin m × Fin m → Block r) → ℝ := fun x => g (x (i₀, j₀)).2 * G x * u (passed (T.s n) (x (i, j)).2)
  have mH : Measurable H := ((g.continuous.measurable.comp (measurable_snd.comp (measurable_pi_apply _))).mul G.continuous.measurable).mul
    (((measurable_of_countable u).comp (passed_mono (T.s n)).measurable).comp (measurable_snd.comp (measurable_pi_apply _)))
  have e (z : Fin m → (T.S n).c.J × St (T.D n) r) : g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) * u (T.gen n z i j) = H ((T.S n).tab m z) := by
    have c1 (p) : clip ((T.S n).tab m z p).1 = T.lap n z p := by rw [T.tab_lap, clip_eq (T.lap_norm n z p)]
    simp only [H]
    rw [hG, (T.S n).tab_ne z h₀, (T.S n).tab_ne z hij, T.gen_passed]
    simp only [c1]
  constructor
  · have mt : Measurable ((T.S n).tab m) := tableau_meas (cell_meas (T.S n).c fr_meas) m
    have a := (mH.comp mt).comp (measurable_snd : Measurable fun p : (((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) × (Fin m → (T.S n).c.J × St (T.D n) r) => p.2)
    have e' : (Function.uncurry fun (_ : ((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) (z : Fin m → (T.S n).c.J × St (T.D n) r) => g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) * u (T.gen n z i j)) = (H ∘ (T.S n).tab m) ∘ fun p => p.2 := funext fun p => e p.2
    rw [e']; exact a
  · refine ⟨‖g‖ * ‖G‖ * C, fun _ z => ?_⟩
    rw [e, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (g.norm_coe_le_norm _) (G.norm_coe_le_norm _) (abs_nonneg _) (norm_nonneg _)) (hu _ (passed_le _ _)) (abs_nonneg _) (by positivity)

/-- Below one the top level is not reached in the limit. -/
theorem not_top {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : ∀ᶠ n in atTop, passed (T.s n) x < T.k n := by
  by_contra hn
  have f : ∃ᶠ n in atTop, passed (T.s n) x = T.k n := (not_eventually.mp hn).mono fun n h => le_antisymm (passed_le _ _) (not_lt.mp h)
  set y := (x + 1) / 2 with hy
  have y1 : y ∈ Ico (0:ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have xy : x < y := by linarith [hx.2]
  have e : ∃ᶠ n in atTop, round (T.s n) x - round (T.s n) y = 0 := f.mono fun n h => by
    have : passed (T.s n) y = T.k n := le_antisymm (passed_le _ _) (h.symm.le.trans (passed_mono (T.s n) xy.le))
    rw [round, round, h, this, sub_self]
  have t := (T.near.shrink x hx).sub (T.near.shrink y y1)
  have := (isClosed_singleton (x := (0:ℝ))).mem_of_frequently_of_tendsto (e.mono fun n h => h) t
  have : x - y = 0 := this
  linarith

/-- Values of a path at the levels. -/
theorem onto_tendsto {β : ℝ → Mat r} (hβ : ∀ᵐ x ∂uniform, ContinuousAt β x) : ∀ᵐ x ∂uniform, Tendsto (fun n => onto (T.s n) β (passed (T.s n) x)) atTop (𝓝 (β x)) := by
  filter_upwards [hβ, inside] with x hx hi
  have t : Tendsto (fun n => β (round (T.s n) x)) atTop (𝓝 (β x)) := hx.tendsto.comp (T.near.shrink x hi)
  refine t.congr' ?_
  filter_upwards [T.not_top hi] with n hn
  rw [onto, if_pos hn, round]

/-- An increasing matrix function is continuous almost everywhere. -/
theorem _root_.Projection.Gibbs.path_cont {β : ℝ → Mat r} (m : Monotone β) (p : ∀ x, 0 ≤ β x) : ∀ᵐ x ∂uniform, ContinuousAt β x := by
  let V : r ⊕ (r × r) → r → ℝ := Sum.elim (fun i => Pi.single i 1) fun q => Pi.single q.1 1 + Pi.single q.2 1
  have c : ∀ᵐ x ∂uniform, ∀ q, ContinuousAt (fun x => Gibbs.quad (V q) (β x)) x := ae_all_iff.mpr fun q => continuity fun a b h => quad_mono _ (m h)
  filter_upwards [c] with x hx
  have sy (y : ℝ) : (β y)ᵀ = β y := by simpa using (nonneg_iff_posSemidef.mp (p y)).isHermitian.eq
  have e : β = fun y => restore fun v => Gibbs.quad v (β y) := funext fun y => (restore_quad (sy y)).symm
  rw [e]
  refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
  exact (((hx (.inr (i, j))).sub (hx (.inl i))).sub (hx (.inl j))).div_const 2

variable {T} {μ : ProbabilityMeasure (Sheet (Block r))} {q : ℝ → Mat r}

theorem mid_props (tr : Track T.law μ q) : (∀ x, 0 ≤ T.mid q x) ∧ Monotone (T.mid q) ∧ ∀ x, T.mid q x ≤ 1 := by
  have s0 := sq_nonneg (Real.sin T.θ)
  have c0 := sq_nonneg (Real.cos T.θ)
  refine ⟨fun x => add_nonneg (smul_nonneg s0 (tr.pos x)) (smul_nonneg c0 (T.β_pos x)), fun x y h => add_le_add (smul_le_smul_of_nonneg_left (tr.mono h) s0) (smul_le_smul_of_nonneg_left (T.β_mono h) c0), fun x => ?_⟩
  refine (add_le_add (smul_le_smul_of_nonneg_left (tr.cap x) s0) (smul_le_smul_of_nonneg_left (T.β_cap x) c0)).trans (le_of_eq ?_)
  rw [← add_smul, Real.sin_sq_add_cos_sq, one_smul]

theorem exists_cov (tr : Track T.law μ q) : ∃ C : ∀ n, Fin (T.k n + 1) → Mat r, (∀ n, ∀ d ≤ T.k n, trail (C n) d = onto (T.s n) (T.mid q) d) ∧ ∀ n, ∑ l, C n l * (C n l)ᵀ = 1 := by
  obtain ⟨a, b, c⟩ := mid_props tr
  choose C h using fun n => climb_path (T.h0 n) (T.hm n) a b c
  exact ⟨C, fun n => (h n).1, fun n => (h n).2⟩

set_option maxHeartbeats 1000000 in
/-- **The covariance of the inputs of a row stays close to the path.** -/
theorem dev_small (tr : Track T.law μ q) {C : ∀ n, Fin (T.k n + 1) → Mat r} (hC : ∀ n, ∀ d ≤ T.k n, trail (C n) d = onto (T.s n) (T.mid q) d) :
    Tendsto (fun n => (T.S n).dev (T.E n) (C n)) atTop (𝓝 0) := by
  have q1 (x : ℝ) : ‖q x‖ ≤ 1 := Pressure.Direct.contraction (tr.pos x) (tr.cap x)
  have o1 (n d : ℕ) : ‖onto (T.s n) q d‖ ≤ 1 := by
    unfold onto; split_ifs
    · exact q1 _
    · exact Pressure.Direct.contraction zero_le_one le_rfl
  have oe (n d : ℕ) (α β : r) : |onto (T.s n) q d α β| ≤ 1 := (entry_le _ _ _).trans (o1 n d)
  have q2 (x : ℝ) (α β : r) : |q x α β| ≤ 1 := (entry_le _ _ _).trans (q1 x)
  have mq (α β : r) : Measurable fun x => q x α β := by
    have := tr.path.meas.measurable
    exact ((continuous_id.matrix_elem α β).measurable).comp this
  have ne : (0 : Fin 2) ≠ 1 := by decide
  let A : r → r → ℕ → ℝ := fun α β n => (T.S n).av (T.E n) 2 fun _ z => (onto (T.s n) q (T.gen n z 0 1) α β - T.lap n z (0, 1) α β) ^ 2
  -- the three terms of the square
  let F : Fin 3 → r → r → (Fin 2 × Fin 2 → Mat r) → ℝ := fun a α β y => ![1, y (0, 1) α β, y (0, 1) α β ^ 2] a
  have ey (α β : r) : Continuous fun y : Fin 2 × Fin 2 → Mat r => y (0, 1) α β := (continuous_apply (0, 1)).matrix_elem α β
  have cF (a : Fin 3) (α β : r) : Continuous (F a α β) := by
    fin_cases a
    · exact continuous_const
    · exact ey α β
    · exact (ey α β).pow 2
  let u : Fin 3 → r → r → ℕ → ℕ → ℝ := fun a α β n d => ![onto (T.s n) q d α β ^ 2, onto (T.s n) q d α β, 1] a
  let v : Fin 3 → r → r → ℝ → ℝ := fun a α β x => ![q x α β ^ 2, q x α β, 1] a
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have sq1 {x : ℝ} (h : |x| ≤ 1) : |x ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h
  have hu (a α β n d) : |u a α β n d| ≤ 1 := by
    fin_cases a
    · exact sq1 (oe _ _ _ _)
    · exact oe _ _ _ _
    · exact abs_one.le
  have hv (a α β x) : |v a α β x| ≤ 1 := by
    fin_cases a
    · exact sq1 (q2 _ _ _)
    · exact q2 _ _ _
    · exact abs_one.le
  have mv (a α β) : Measurable (v a α β) := by
    fin_cases a
    · exact (mq α β).pow_const 2
    · exact mq α β
    · exact measurable_const
  have conv := T.onto_tendsto (path_cont tr.mono tr.pos)
  have hc (a α β) : ∀ᵐ x ∂uniform, Tendsto (fun n => u a α β n (passed (T.s n) x)) atTop (𝓝 (v a α β x)) := by
    filter_upwards [conv] with x hx
    have e : Tendsto (fun n => onto (T.s n) q (passed (T.s n) x) α β) atTop (𝓝 (q x α β)) := ((continuous_id.matrix_elem α β).tendsto _).comp hx
    fin_cases a
    · exact e.pow 2
    · exact e
    · exact tendsto_const_nhds
  have At (α β : r) : Tendsto (A α β) atTop (𝓝 0) := by
    have t := tendsto_finsetSum Finset.univ fun a _ => (T.avg tr (cF a α β) 1 ne ne (mv a α β) (fun n d _ => hu a α β n d) (hv a α β) (hc a α β)).const_mul (c a)
    have z : ∑ a, c a * ∫ R, (1 : ℝ →ᵇ ℝ) (age (r := r) ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * F a α β (fun p => clip (R p.1 p.2).1) * v a α β (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) ∂(μ : Measure (Sheet (Block r))) = 0 := by
      have i (a) : Integrable (fun R : Sheet (Block r) => (1 : ℝ →ᵇ ℝ) (age (r := r) ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * F a α β (fun p => clip (R p.1 p.2).1) * v a α β (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R)) (μ : Measure (Sheet (Block r))) := by
        obtain ⟨G, hG⟩ := exists_soft (r := r) (cF a α β)
        have cp : Continuous (pan (X := Block r) 2) := continuous_pi fun p => (continuous_apply _).comp (continuous_apply _)
        have m : Measurable fun R : Sheet (Block r) => G (pan 2 R) * v a α β (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) := (G.continuous.comp cp).measurable.mul ((mv a α β).comp (age_meas _ _))
        refine (Integrable.of_bound m.aestronglyMeasurable (‖G‖ * 1) (Eventually.of_forall fun R => ?_)).congr (Eventually.of_forall fun R => ?_)
        · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (G.norm_coe_le_norm _) (hv _ _ _ _) (abs_nonneg _) (norm_nonneg _)
        · change G (pan 2 R) * _ = 1 * _ * _
          rw [hG, one_mul]; rfl
      rw [← Finset.sum_congr rfl fun a _ => integral_const_mul (c a) _, ← integral_finsetSum _ fun a _ => (i a).const_mul _]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [tr.edge 0 1 (by decide)] with R hR
      rw [Fin.sum_univ_three]
      have e : clip (R 0 1).1 = q (age 0 1 R) := by rw [hR, clip_eq (q1 _)]
      change 1 * (1 * 1 * q (age 0 1 R) α β ^ 2) + -2 * (1 * clip (R 0 1).1 α β * q (age 0 1 R) α β) + 1 * (1 * clip (R 0 1).1 α β ^ 2 * 1) = 0
      rw [e]; ring
    rw [z] at t
    refine t.congr fun n => ?_
    rw [← (T.S n).av_sum (T.E n) 2 Finset.univ c fun a => T.term_ok n (cF a α β) 1 ne ne fun d _ => hu a α β n d]
    congr 1
    funext _ y
    rw [Fin.sum_univ_three]
    change 1 * (1 * 1 * onto (T.s n) q (T.gen n y 0 1) α β ^ 2) + -2 * (1 * T.lap n y (0, 1) α β * onto (T.s n) q (T.gen n y 0 1) α β) + 1 * (1 * T.lap n y (0, 1) α β ^ 2 * 1) = _
    ring
  -- from squares to absolute values
  have s1 : Real.sin T.θ ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have offe (n : ℕ) (z : Fin 2 → (T.S n).c.J × St (T.D n) r) : (T.S n).off (C n) (z 0) (z 1) = Real.sin T.θ ^ 2 * ∑ α, ∑ β, |onto (T.s n) q (T.gen n z 0 1) α β - T.lap n z (0, 1) α β| := by
    have hd := T.gen_le n z 0 1
    rw [Scene.off, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    change |trail (C n) (T.gen n z 0 1) α β - (Real.sin (T.S n).θ ^ 2 * T.lap n z (0, 1) α β + Real.cos (T.S n).θ ^ 2 * trail (T.S n).P.B (T.gen n z 0 1) α β)| = _
    rw [hC n _ hd, T.hB n _ hd, T.angle n]
    have h1 : onto (T.s n) (T.mid q) (T.gen n z 0 1) α β = Real.sin T.θ ^ 2 * onto (T.s n) q (T.gen n z 0 1) α β + Real.cos T.θ ^ 2 * onto (T.s n) T.β (T.gen n z 0 1) α β := by
      unfold onto
      split_ifs
      · rfl
      · rw [← add_mul, Real.sin_sq_add_cos_sq, one_mul]
    rw [h1, ← abs_of_nonneg (sq_nonneg (Real.sin T.θ)), ← abs_mul, abs_of_nonneg (sq_nonneg (Real.sin T.θ))]
    congr 1; ring
  have bnd (n : ℕ) {η : ℝ} (hη : 0 < η) : (T.S n).dev (T.E n) (C n) ≤ ∑ α, ∑ β, (η / 2 + (2 * η)⁻¹ * A α β n) := by
    obtain ⟨Q, hQ, j⟩ := (T.S n).joint (T.E n) 2
    let D : r → r → ((((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) × (Fin 2 → (T.S n).c.J × St (T.D n) r)) → ℝ := fun α β p => onto (T.s n) q (T.gen n p.2 0 1) α β - T.lap n p.2 (0, 1) α β
    have mD (α β) : Measurable (D α β) := by
      have a := (T.term_ok n (cF 0 α β) 1 ne ne fun d _ => hu 1 α β n d).1
      have b := (T.term_ok n (cF 1 α β) 1 ne ne fun d _ => hu 2 α β n d).1
      have e : D α β = fun p => (1 * 1 * onto (T.s n) q (T.gen n p.2 0 1) α β) - 1 * T.lap n p.2 (0, 1) α β * 1 := by funext p; simp only [D]; ring
      rw [e]; exact a.sub b
    have bD (α β p) : |D α β p| ≤ 2 := (abs_sub _ _).trans (by linarith [oe n (T.gen n p.2 0 1) α β, (entry_le _ α β).trans (T.lap_norm n p.2 (0, 1))])
    have i1 (α β) : Integrable (fun p => |D α β p|) Q := Integrable.of_bound (mD α β).abs.aestronglyMeasurable 2 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_abs]; exact bD _ _ _)
    have i2 (α β) : Integrable (fun p => D α β p ^ 2) Q := Integrable.of_bound ((mD α β).pow_const 2).aestronglyMeasurable (2 ^ 2) (Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bD _ _ _) 2)
    have e1 : (T.S n).dev (T.E n) (C n) = ∫ p, Real.sin T.θ ^ 2 * ∑ α, ∑ β, |D α β p| ∂Q := by
      rw [Scene.dev]
      simp only [offe]
      refine j (fun _ z => Real.sin T.θ ^ 2 * ∑ α, ∑ β, |onto (T.s n) q (T.gen n z 0 1) α β - T.lap n z (0, 1) α β|)
        ((Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (mD α β).abs).const_mul _) ⟨1 * ∑ _α : r, ∑ _β : r, 2, fun ω z => ?_⟩
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _)]
      exact mul_le_mul s1 (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => bD α β (ω, z)) (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _) zero_le_one
    have e2 (α β) : A α β n = ∫ p, D α β p ^ 2 ∂Q := j (fun _ z => (onto (T.s n) q (T.gen n z 0 1) α β - T.lap n z (0, 1) α β) ^ 2) ((mD α β).pow_const 2) ⟨2 ^ 2, fun ω z => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bD α β (ω, z)) 2⟩
    have ir (α β) : Integrable (fun p => η / 2 + (2 * η)⁻¹ * D α β p ^ 2) Q := (integrable_const _).add ((i2 α β).const_mul _)
    have e3 : ∑ α, ∑ β, (η / 2 + (2 * η)⁻¹ * A α β n) = ∫ p, ∑ α, ∑ β, (η / 2 + (2 * η)⁻¹ * D α β p ^ 2) ∂Q := by
      rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ir α β]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [integral_finsetSum _ fun β _ => ir α β]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [integral_add (integrable_const _) ((i2 α β).const_mul _), integral_const_mul, e2, integral_const, probReal_univ, one_smul]
    rw [e1, e3]
    refine integral_mono ((integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => i1 α β).const_mul _) (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => ir α β) fun p => ?_
    have n0 : 0 ≤ ∑ α, ∑ β, |D α β p| := Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _
    refine ((mul_le_mul_of_nonneg_right s1 n0).trans (one_mul _).le).trans (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => ?_)
    have w := sq_nonneg (|D α β p| - η)
    have w2 : |D α β p| ^ 2 = D α β p ^ 2 := sq_abs _
    have : η / 2 + (2 * η)⁻¹ * D α β p ^ 2 = |D α β p| + (|D α β p| - η) ^ 2 / (2 * η) := by rw [← w2]; field_simp; ring
    rw [this]
    exact le_add_of_nonneg_right (by positivity)
  have dn (n : ℕ) : 0 ≤ (T.S n).dev (T.E n) (C n) := by
    rw [Scene.dev, Scene.av, draws]
    exact integral_nonneg fun ω => integral_nonneg fun z => Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun β _ => abs_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c0 : ℝ := Fintype.card r * Fintype.card r with hc0
  have c1 : 0 ≤ c0 := by positivity
  set η := ε / (c0 + 1) with hη
  have η0 : 0 < η := by positivity
  have lim : Tendsto (fun n => ∑ α, ∑ β, (η / 2 + (2 * η)⁻¹ * A α β n)) atTop (𝓝 (∑ _α : r, ∑ _β : r, (η / 2 + (2 * η)⁻¹ * 0))) :=
    tendsto_finsetSum _ fun α _ => tendsto_finsetSum _ fun β _ => tendsto_const_nhds.add ((At α β).const_mul _)
  have val : ∑ _α : r, ∑ _β : r, (η / 2 + (2 * η)⁻¹ * 0) < ε := by
    simp only [mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, ← hc0, hη, div_div, mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  obtain ⟨n0, h⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds val))
  refine ⟨n0, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (dn n)]
  exact (bnd n η0).trans_lt (h n hn)
end March
end Projection.Gibbs
#print axioms Projection.Gibbs.March.dev_small
