import Pursuit.TreeField
import Pursuit.RootSteady
import Pursuit.Probe
/-! **A finite system with several Gaussian perturbations.** The base energy depends on bounded rows
and on the Gaussian marks of a tree. Each perturbation is linear in the marks, in directions
orthogonal to the others and not felt by the base energy. One perturbation at a time gives a
`Probe`, and the concentration bound on the tree makes its linear term close to its mean. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

section light
variable {ι : Type} [Fintype ι]

/-- The sum of the absolute values. -/
def mass1 (y : ι → ℝ) : ℝ := ∑ i, |y i|

theorem mass1_meas : Measurable (mass1 (ι := ι)) := Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply i).abs

theorem mass1_nonneg (y : ι → ℝ) : 0 ≤ mass1 y := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass1_exp (r : ℝ) : Integrable (fun y : ι → ℝ => Real.exp (r * mass1 y)) (gauss ι) := by
  have one : Integrable (fun y : ℝ => Real.exp (r * |y|)) (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_gaussianReal r).add (integrable_exp_mul_gaussianReal (-r))).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
    rcases abs_cases y with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q]
    · linarith [Real.exp_pos (-r * y)]
    · rw [show r * -y = -r * y by ring]; linarith [Real.exp_pos (r * y)]
  have := Integrable.fintype_prod (f := fun (_ : ι) (y : ℝ) => Real.exp (r * |y|)) (μ := fun _ => gaussianReal 0 1) fun _ => one
  refine this.congr (Eventually.of_forall fun y => ?_)
  simp only [mass1, Finset.mul_sum, Real.exp_sum]

theorem mass1_light {K : ℝ} (hK : 0 ≤ K) : Light (gauss ι) fun y => K * mass1 y :=
  ⟨mass1_meas.const_mul K, fun y => mul_nonneg hK (mass1_nonneg y), fun r => by simpa only [mul_assoc] using mass1_exp (ι := ι) (r * K)⟩

theorem mass1_int : Integrable (mass1 (ι := ι)) (gauss ι) := by
  refine (mass1_exp (ι := ι) 1).mono' mass1_meas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mass1_nonneg y), one_mul]
  linarith [Real.add_one_le_exp (mass1 y)]
end light

/-- The linear form of a direction. -/
def pair {ι : Type} [Fintype ι] {k : ℕ} (t m : Coef ι k) : ℝ := ∑ l, ∑ i, t l i * m l i

/-- A finite system. -/
structure Stir (ι : Type) [Fintype ι] (k : ℕ) (Y : Type) [MeasurableSpace Y] (M : ℕ) (U : Type) [MeasurableSpace U] (J : Type) where
  B : (Fin M → Y) → Coef ι k → U → ℝ
  B_meas : Measurable fun q : ((Fin M → Y) × Coef ι k) × U => B q.1.1 q.1.2 q.2
  a : ℝ
  C : ℝ
  C0 : 0 ≤ C
  grow : ∀ y m u, |B y m u| ≤ a + C * ∑ l, mass1 (m l)
  t : J → U → Coef ι k
  t_meas : ∀ j, Measurable (t j)
  D : ℝ
  D0 : 0 ≤ D
  t_le : ∀ j u l i, |t j u l i| ≤ D
  orth : ∀ j j', j ≠ j' → ∀ d u u', meet d (t j u) (t j' u') = 0
  V : J → ℝ
  size : ∀ j u, meet k (t j u) (t j u) = V j
  calm : ∀ j u d ε y m u', B y (fun l i => m l i + if (l:ℕ) ≤ d then ε * t j u l i else 0) u' = B y m u'
  r : ℝ
  r_pos : 0 < r
  rows : ∀ y i z m u, |B (Function.update y i z) m u - B y m u| ≤ r
  L : ℝ
  L_pos : 0 < L
  root : ∀ y m m' u, (∀ l, l ≠ 0 → m l = m' l) → |B y m u - B y m' u| ≤ L * len (m 0 - m' 0)

theorem meet_top {ι : Type} [Fintype ι] {k : ℕ} (t u : Coef ι k) : meet k t u = pair t u :=
  Finset.sum_congr rfl fun m _ => if_pos (Nat.lt_succ_iff.mp m.2)

theorem meet_sq_le {ι : Type} [Fintype ι] {k : ℕ} (d : ℕ) (t u : Coef ι k) {v : ℝ} (ht : meet k t t = v) (hu : meet k u u = v) : |meet d t u| ≤ v := by
  have h (m : Fin (k + 1)) (i : ι) : |t m i * u m i| ≤ (t m i * t m i + u m i * u m i) / 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (|t m i| - |u m i|), abs_mul_abs_self (t m i), abs_mul_abs_self (u m i)]
  rw [meet_top] at ht hu
  have a : |meet d t u| ≤ ∑ m, ∑ i, (t m i * t m i + u m i * u m i) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    split_ifs
    · exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h m i)
    · rw [abs_zero]
      exact Finset.sum_nonneg fun i _ => (abs_nonneg _).trans (h m i)
  refine a.trans (le_of_eq ?_)
  simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
  change pair t t / 2 + pair u u / 2 = v
  rw [ht, hu]; ring

variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]

namespace Stir
variable (S : Stir ι k Y M U J)

/-- The energy at given amplitudes. -/
def H (x : J → ℝ) (z : ((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) : ℝ :=
  S.B z.1.1 (Fin.cons z.1.2 z.2) u + ∑ j, x j * pair (S.t j u) (Fin.cons z.1.2 z.2)

/-- The rate of growth in the marks. -/
def K (x : J → ℝ) : ℝ := S.C + (∑ j, |x j|) * S.D

omit [DecidableEq J] in
theorem K0 (x : J → ℝ) : 0 ≤ S.K x := add_nonneg S.C0 (mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) S.D0)

omit [Fintype J] [DecidableEq J] in
theorem pair_le (j : J) (u : U) (m : Coef ι k) : |pair (S.t j u) m| ≤ S.D * ∑ l, mass1 (m l) := by
  unfold pair mass1
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (S.t_le _ _ _ _) (abs_nonneg _)

omit [Fintype J] [DecidableEq J] in
theorem pair_meas (j : J) : Measurable fun q : Coef ι k × U => pair (S.t j q.2) q.1 := by
  unfold pair
  refine Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun i _ => ?_
  have a : Measurable fun q : Coef ι k × U => S.t j q.2 l i := (measurable_pi_apply i).comp ((measurable_pi_apply l).comp ((S.t_meas j).comp measurable_snd))
  exact a.mul ((measurable_pi_apply i).comp ((measurable_pi_apply l).comp measurable_fst))

omit [DecidableEq J] in
theorem load (x : J → ℝ) : Load (fun y => S.K x * mass1 y) (fun p : (Fin M → Y) × (ι → ℝ) => S.a + S.K x * mass1 p.2) (S.H x) where
  meas := by
    have mc : Measurable fun q : (((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ)) × U => (Fin.cons q.1.1.2 q.1.2 : Coef ι k) :=
      cons_meas.comp (measurable_fst.fst.snd.prodMk measurable_fst.snd)
    refine Measurable.add (S.B_meas.comp ((measurable_fst.fst.fst.prodMk mc).prodMk measurable_snd)) ?_
    exact Finset.measurable_fun_sum _ fun j _ => ((S.pair_meas j).comp (mc.prodMk measurable_snd)).const_mul _
  grow p z u := by
    set m : Coef ι k := Fin.cons p.2 z with hm
    have e : ∑ l, mass1 (m l) = mass1 p.2 + ∑ i, mass1 (z i) := by rw [Fin.sum_univ_succ]; simp [hm]
    have q : |∑ j, x j * pair (S.t j u) m| ≤ (∑ j, |x j|) * S.D * ∑ l, mass1 (m l) := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (S.pair_le j u m) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add (S.grow _ _ _) q).trans (le_of_eq ?_))
    rw [e, ← Finset.mul_sum, K]; ring

theorem H_update (x : J → ℝ) (j : J) (y : ℝ) (z : ((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ)) (u : U) :
    S.H (Function.update x j y) z u = S.H (Function.update x j 0) z u + y * pair (S.t j u) (Fin.cons z.1.2 z.2) := by
  simp only [H]
  rw [add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self, zero_mul, zero_add]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Function.update_of_ne (Finset.ne_of_mem_erase hi)]

variable (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- The law of the rows and the root marks. -/
abbrev site (M : ℕ) (ι : Type) [Fintype ι] (ν : Measure Y) [IsProbabilityMeasure ν] : Measure ((Fin M → Y) × (ι → ℝ)) :=
  (Measure.pi fun _ : Fin M => ν).prod (gauss ι)

omit [Fintype J] [DecidableEq J] in
theorem a_int (K : ℝ) : Integrable (fun p : (Fin M → Y) × (ι → ℝ) => S.a + K * mass1 p.2) (site M ι ν) :=
  (integrable_const _).add ((mass1_int.comp_snd _).const_mul _)

omit [DecidableEq J] in
/-- The log normalizer at given amplitudes is close to its mean. -/
theorem steady (h0 : ∀ i, 0 < s i) (hM : 0 < M) (x : J → ℝ) {L₁ : ℝ} (h1 : ∀ u, len (∑ j, x j • S.t j u 0) ≤ L₁) :
    ∫ ω, |c.press ρ (S.H x) ω - ∫ ω', c.press ρ (S.H x) ω' ∂(site M ι ν).prod c.μ| ∂(site M ι ν).prod c.μ ≤
      2 * c.noise + 3 * (S.r * √M) + 6 * (S.L + L₁) := by
  have hb := mass1_light (ι := ι) (S.K0 x)
  have ld := S.load x
  have L0 : 0 ≤ L₁ := by
    obtain ⟨u⟩ := ρ.nonempty_of_neZero
    exact (Real.sqrt_nonneg _).trans (h1 u)
  set R := Gibbs.root (gauss ι) s ρ (S.H x) with hR
  set Q := (site M ι ν).prod c.μ with hQ
  have ip := (c.press_mean (σ := site M ι ν) (ρ := ρ) hb h0 ld (S.a_int ν _)).1
  have rm : Measurable R := (value_ok hb k s h0).choose_spec ld.tame |>.1
  have mix := steady_mix (ν := ν) hM rm (c := S.r) (L := S.L + L₁) S.r_pos (by linarith [S.L_pos])
    (fun ξ y i z => root_close hb h0 ld fun q u => by simpa [H] using S.rows y i z (Fin.cons ξ q) u)
    (fun y ξ ξ' => root_close hb h0 ld fun q u => by
      have a := S.root y (Fin.cons ξ q) (Fin.cons ξ' q) u fun l hl => by
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hl
        simp
      have b (j : J) : pair (S.t j u) (Fin.cons ξ q) - pair (S.t j u) (Fin.cons ξ' q) = ∑ i, S.t j u 0 i * (ξ - ξ') i := by
        unfold pair
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib, Pi.sub_apply, mul_sub]
      have e : S.H x ((y, ξ), q) u - S.H x ((y, ξ'), q) u = (S.B y (Fin.cons ξ q) u - S.B y (Fin.cons ξ' q) u) + ∑ i, (∑ j, x j • S.t j u 0) i * (ξ - ξ') i := by
        simp only [H]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        simp_rw [← mul_sub, b, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [e, add_mul]
      refine (abs_add_le _ _).trans (add_le_add (by simpa using a) ?_)
      have cs : |∑ i, (∑ j, x j • S.t j u 0) i * (ξ - ξ') i| ≤ len (∑ j, x j • S.t j u 0) * len (ξ - ξ') := by
        rw [len, len, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
      exact cs.trans (mul_le_mul_of_nonneg_right (h1 u) (Real.sqrt_nonneg _)))
  obtain ⟨iR, dR⟩ := mix
  set e := ∫ z, R z ∂site M ι ν with he
  have near := c.press_dist (σ := site M ι ν) (ρ := ρ) hb ld
  have iR' : Integrable (fun ω : ((Fin M → Y) × (ι → ℝ)) × c.A => R ω.1) Q := iR.comp_fst c.μ
  have i1 : Integrable (fun ω => |c.press ρ (S.H x) ω - R ω.1|) Q := (ip.sub iR').abs
  have i2 : Integrable (fun ω : ((Fin M → Y) × (ι → ℝ)) × c.A => |R ω.1 - e|) Q := (iR'.sub (integrable_const e)).abs
  have m1 : |∫ ω', c.press ρ (S.H x) ω' ∂Q - e| ≤ c.noise := by
    have : e = ∫ ω, R ω.1 ∂Q := by rw [integral_fun_fst (f := R)]; simp [he]
    rw [this, ← integral_sub ip iR', ← near]
    exact abs_integral_le_integral_abs
  have t := integral_mono ((ip.sub (integrable_const (∫ ω', c.press ρ (S.H x) ω' ∂Q))).abs) ((i1.add i2).add (integrable_const c.noise)) fun ω => by
    have a := abs_sub_le (c.press ρ (S.H x) ω) (R ω.1) (∫ ω', c.press ρ (S.H x) ω' ∂Q)
    have b := abs_sub_le (R ω.1) e (∫ ω', c.press ρ (S.H x) ω' ∂Q)
    rw [abs_sub_comm e] at b
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith
  simp only [Pi.add_apply, Pi.sub_apply] at t
  have i12 : Integrable (fun ω => |c.press ρ (S.H x) ω - R ω.1| + |R ω.1 - e|) Q := i1.add i2
  rw [integral_add i12 (integrable_const _), integral_add i1 i2, near, integral_const, probReal_univ, one_smul] at t
  have dR' : ∫ ω, |R ω.1 - e| ∂Q ≤ 3 * (S.r * √M) + 6 * (S.L + L₁) := by
    refine (le_of_eq ?_).trans dR
    rw [integral_fun_fst (f := fun z => |R z - e|)]; simp
  linarith
end Stir
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.steady
