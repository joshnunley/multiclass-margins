import Pursuit.Sheeted
/-! **A sequence of systems on finer and finer trees.** The averages of functions of the overlaps and
of the levels converge along the sequence, once the array laws converge. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

/-- The systems, with fixed paths of the outside field and of the linear field. -/
structure March (r : Type) [Fintype r] [DecidableEq r] (X Y : Type) [Fintype X] [MeasurableSpace Y] where
  k : ℕ → ℕ
  s : ∀ n, Fin (k n) → ℝ
  h1 : ∀ n i, s n i < 1
  near : Refine fun n => round (s n)
  M : ℕ → ℕ
  D : ℕ → ℕ
  D_pos : ∀ n, 0 < D n
  grow : Tendsto D atTop atTop
  J : ℕ → ℕ
  S : ∀ n, Scene r (s n) (M n) (D n) X Y (Fin (J n))
  E : ∀ n, Finset (Fin (M n))
  α : ℝ
  rate : Tendsto (fun n => ((E n).card : ℝ) / D n) atTop (𝓝 α)
  θ : ℝ
  angle : ∀ n, (S n).θ = θ
  h : Pot Y r
  pot : ∀ n, (S n).h = h
  calm : Tendsto (fun n => (S n).wave / D n) atTop (𝓝 0)
  β : ℝ → Mat r
  a : ℝ → Mat r
  β_path : Path β
  β_mono : Monotone β
  β_right : Right β
  β_pos : ∀ x, 0 ≤ β x
  β_cap : ∀ x, β x ≤ 1
  a_path : Path a
  a_mono : Monotone a
  a_right : Right a
  a_pos : ∀ x, 0 ≤ a x
  K : ℝ
  a_le : ∀ x, ‖a x‖ ≤ K
  hB : ∀ n, ∀ d ≤ k n, trail (S n).P.B d = onto (s n) β d
  hA : ∀ n, ∀ d ≤ k n, trail (S n).P.A d = a (code (s n) d)

/-- Entries cut off at one. -/
def clip {r : Type} (A : Mat r) : Mat r := of fun i j => max (-1) (min 1 (A i j))

theorem clip_cont {r : Type} [Fintype r] [DecidableEq r] : Continuous (clip (r := r)) := by
  refine continuous_matrix fun i j => ?_
  exact continuous_const.max (continuous_const.min (continuous_id.matrix_elem i j))

theorem clip_eq {r : Type} [Fintype r] [DecidableEq r] {A : Mat r} (h : ‖A‖ ≤ 1) : clip A = A := by
  ext i j
  have := abs_le.mp ((entry_le A i j).trans h)
  rw [clip, of_apply, min_eq_right this.2, max_eq_right this.1]

/-- A continuous function of the overlaps, cut off. -/
theorem exists_soft {r : Type} [Fintype r] [DecidableEq r] {m : ℕ} {F : (Fin m × Fin m → Mat r) → ℝ} (cF : Continuous F) :
    ∃ G : (Fin m × Fin m → Block r) →ᵇ ℝ, ∀ x, G x = F fun p => clip (x p).1 := by
  have cc : Continuous fun x : Fin m × Fin m → Block r => F fun p => clip (x p).1 := cF.comp (continuous_pi fun p => clip_cont.comp (continuous_fst.comp (continuous_apply p)))
  let B : Set (Fin m × Fin m → Mat r) := {y | ∀ p i j, y p i j ∈ Icc (-1:ℝ) 1}
  have e : B = univ.pi fun _ => (univ.pi fun _ => univ.pi fun _ => Icc (-1:ℝ) 1 : Set (r → r → ℝ)) := by
    exact Set.ext fun y => ⟨fun h p _ i _ j _ => h p i j, fun h p i j => h p trivial i trivial j trivial⟩
  have cB : IsCompact B := by
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨C, hC⟩ := cB.exists_bound_of_continuousOn cF.continuousOn
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ cc C fun x => hC _ fun p i j => ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun _ => rfl⟩

namespace March
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] (T : March r X Y)

/-- A subsequence. -/
def sub {φ : ℕ → ℕ} (hφ : StrictMono φ) : March r X Y where
  k n := T.k (φ n)
  s n := T.s (φ n)
  h1 n := T.h1 (φ n)
  near := ⟨fun n => T.near.meas (φ n), fun t ht => (T.near.shrink t ht).comp hφ.tendsto_atTop⟩
  M n := T.M (φ n)
  D n := T.D (φ n)
  D_pos n := T.D_pos (φ n)
  grow := T.grow.comp hφ.tendsto_atTop
  J n := T.J (φ n)
  S n := T.S (φ n)
  E n := T.E (φ n)
  α := T.α
  rate := T.rate.comp hφ.tendsto_atTop
  θ := T.θ
  angle n := T.angle (φ n)
  h := T.h
  pot n := T.pot (φ n)
  calm := T.calm.comp hφ.tendsto_atTop
  β := T.β
  a := T.a
  β_path := T.β_path
  β_mono := T.β_mono
  β_right := T.β_right
  β_pos := T.β_pos
  β_cap := T.β_cap
  a_path := T.a_path
  a_mono := T.a_mono
  a_right := T.a_right
  a_pos := T.a_pos
  K := T.K
  a_le := T.a_le
  hB n := T.hB (φ n)
  hA n := T.hA (φ n)

theorem h0 (n : ℕ) : ∀ i, 0 < T.s n i := (T.S n).h0
theorem hm (n : ℕ) : StrictMono (T.s n) := (T.S n).hm

/-- The common level of two replicas. -/
abbrev gen (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (i j : Fin m) : ℕ := (T.S n).c.dist (z i).1 (z j).1

/-- Their overlap. -/
abbrev lap (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (p : Fin m × Fin m) : Mat r := (fr (z p.1).2)ᵀ * fr (z p.2).2

theorem lap_norm (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (p : Fin m × Fin m) : ‖T.lap n z p‖ ≤ 1 := overlap_norm (fr_unit _) (fr_unit _)

theorem gen_le (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (i j : Fin m) : T.gen n z i j ≤ T.k n := Stir.top_le (T.S n).c _ _

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

theorem tab_lap (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (p : Fin m × Fin m) : ((T.S n).tab m z p).1 = T.lap n z p := by
  obtain ⟨i, j⟩ := p
  by_cases h : i = j
  · subst h; rw [Scene.tab_eq, lap, fr_unit]
  · rw [Scene.tab_ne _ _ h]

/-- The array laws. -/
def law (n : ℕ) : ProbabilityMeasure (Sheet (Block r)) := (T.S n).sheet (T.h1 n) (T.E n)

theorem aged : Aged T.law fun n => round (T.s n) := ⟨T.near, fun n _ _ h => (T.S n).sheet_age (T.h1 n) (T.E n) h⟩

theorem round_passed (n : ℕ) (x : ℝ) : passed (T.s n) (round (T.s n) x) = passed (T.s n) x := passed_code (T.h0 n) (T.hm n) (passed_le _ _)

theorem gen_passed (n : ℕ) {m : ℕ} (z : Fin m → (T.S n).c.J × St (T.D n) r) (i j : Fin m) : passed (T.s n) (code (T.s n) (T.gen n z i j)) = T.gen n z i j :=
  (T.S n).level_code _ _

variable {T} {μ : ProbabilityMeasure (Sheet (Block r))} {q : ℝ → Mat r}

/-- **Averages converge.** -/
theorem avg (tr : Track T.law μ q) {m : ℕ} {F : (Fin m × Fin m → Mat r) → ℝ} (cF : Continuous F) (g : ℝ →ᵇ ℝ) {i₀ j₀ i j : Fin m} (h₀ : i₀ ≠ j₀) (hij : i ≠ j) {u : ℕ → ℕ → ℝ} {v : ℝ → ℝ} (mv : Measurable v)
    {C : ℝ} (hu : ∀ n, ∀ d ≤ T.k n, |u n d| ≤ C) (hv : ∀ x, |v x| ≤ C) (c : ∀ᵐ x ∂uniform, Tendsto (fun n => u n (passed (T.s n) x)) atTop (𝓝 (v x))) :
    Tendsto (fun n => (T.S n).av (T.E n) m fun _ z => g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) * u n (T.gen n z i j)) atTop
      (𝓝 (∫ R, g (age i₀ j₀ R) * F (fun p => clip (R p.1 p.2).1) * v (age i j R) ∂(μ : Measure (Sheet (Block r))))) := by
  obtain ⟨G, hG⟩ := exists_soft (r := r) cF
  have cp : Continuous (pan (X := Block r) m) := continuous_pi fun p => (continuous_apply _).comp (continuous_apply _)
  have ca : Continuous fun x : Fin m × Fin m → Block r => (x (i₀, j₀)).2 := continuous_snd.comp (continuous_apply _)
  let H : (Fin m × Fin m → Block r) →ᵇ ℝ := g.compContinuous ⟨_, ca⟩ * G
  have mu (n : ℕ) : Measurable fun x : ℝ => u n (passed (T.s n) x) := (measurable_of_countable (u n)).comp (passed_mono (T.s n)).measurable
  have hij' : (i:ℕ) ≠ j := Fin.val_ne_of_ne hij
  have t := tr.avg T.aged (H.compContinuous ⟨_, cp⟩) hij' (u := fun n x => u n (passed (T.s n) x)) mu mv (fun n x => hu n _ (passed_le _ _)) hv (c.mono fun x hx => by simpa only [round_passed] using hx)
  have lim : ∫ R, (H.compContinuous ⟨_, cp⟩) R * v (age i j R) ∂(μ : Measure (Sheet (Block r))) = ∫ R, g (age i₀ j₀ R) * F (fun p => clip (R p.1 p.2).1) * v (age i j R) ∂(μ : Measure (Sheet (Block r))) := by
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    change g (R i₀ j₀).2 * G (pan m R) * _ = _
    rw [hG]; rfl
  rw [lim] at t
  refine t.congr fun n => ?_
  have mG : Measurable fun x : Fin m × Fin m → Block r => H x * u n (passed (T.s n) (x (i, j)).2) :=
    H.continuous.measurable.mul ((mu n).comp (measurable_snd.comp (measurable_pi_apply _)))
  have e := (T.S n).sheet_av (T.h1 n) (T.E n) mG (B := ‖H‖ * C) fun z => by
    rw [abs_mul]; exact mul_le_mul (H.norm_coe_le_norm _) (hu n _ (passed_le _ _)) (abs_nonneg _) (norm_nonneg _)
  refine Eq.trans (Eq.trans ?_ e) ?_
  · rfl
  · congr 1
    funext _ z
    change g ((T.S n).tab m z (i₀, j₀)).2 * G _ * u n (passed (T.s n) ((T.S n).tab m z (i, j)).2) = _
    have c1 (p) : clip ((T.S n).tab m z p).1 = T.lap n z p := by rw [T.tab_lap, clip_eq (T.lap_norm n z p)]
    rw [hG, (T.S n).tab_ne z h₀, (T.S n).tab_ne z hij, T.gen_passed]
    simp only [c1]
end March
end Projection.Gibbs
#print axioms Projection.Gibbs.March.avg
