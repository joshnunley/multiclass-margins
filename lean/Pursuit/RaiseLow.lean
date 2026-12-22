import Pursuit.RowBlend
import Pursuit.LowerPath
import Pursuit.MarchPair
/-! **The change of dimension in the limit.** Along converging systems one more dimension adds at
least the entropy term of the limit path. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Clock Projection.Clock.Bulk Projection.Pressure
open Projection.Pressure.Direct (spin)

theorem size1_cont {r : Type} [Fintype r] [DecidableEq r] : Continuous (size1 : Mat r → ℝ) :=
  continuous_finsetSum _ fun α _ => continuous_finsetSum _ fun β _ => (continuous_id.matrix_elem α β).abs

theorem code_next {k : ℕ} {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {d : ℕ} (hd : d < k) : code s d ≤ code s (d + 1) :=
  code_mono h0 hm (Set.mem_Iic.mpr hd.le) (Set.mem_Iic.mpr hd) (Nat.le_succ d)

namespace Floor
variable {r : Type} [Fintype r] [DecidableEq r] {Y : Type} [MeasurableSpace Y] (F : Floor r Y)
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- The systems at chosen dimensions. -/
def march {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) : March r Empty Y := F.plan.march hp (Real.pi / 2) hx

variable {F} {pick : ℕ → ℕ} {hp : Tendsto pick atTop atTop} {x : ℕ → ℝ} {hx : ∀ i, x i ∈ Ioc (1:ℝ) 2} {χ : ℕ → ℕ} {hχ : StrictMono χ}

theorem mix_eq (p : ℝ → Mat r) : ((F.march hp hx).sub hχ).mix p = F.α • p := by
  have a : ((F.march hp hx).sub hχ).θ = Real.pi / 2 := rfl
  have b : ((F.march hp hx).sub hχ).α = F.α := rfl
  rw [March.mix, a, b, Real.sin_pi_div_two, one_pow, sub_self, zero_smul, zero_add, one_smul]

theorem mid_eq (q : ℝ → Mat r) : ((F.march hp hx).sub hχ).mid q = q := by
  have a : ((F.march hp hx).sub hχ).θ = Real.pi / 2 := rfl
  funext y
  rw [March.mid, a, Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, one_smul, zero_pow two_ne_zero, zero_smul, add_zero]

variable {μ : ProbabilityMeasure (Sheet (Block r))} {q p : ℝ → Mat r} {C : ∀ n, Fin (F.k (χ n) + 1) → Mat r} (Z : Settled ((F.march hp hx).sub hχ) μ q p C)

include Z in
/-- **The responses converge in the mean.** -/
theorem drag_lim {A : ∀ n, Fin (F.k (χ n) + 1) → Mat r} (hA : ∀ n, ∀ d ≤ F.k (χ n), trail (A n) d = (F.α • p) (code (F.s (χ n)) d)) {m : ℕ → ℕ}
    (hm : Tendsto (fun n => (m n / (F.D₀ + pick (χ n) : ℕ) : ℝ)) atTop (𝓝 F.α)) :
    Tendsto (fun n => ∫ z, size1 ((m n / (F.D₀ + pick (χ n) : ℕ) : ℝ) • hatOf F.ν (F.s (χ n)) F.h (fun α l β => C n l α β) (passed (F.s (χ n)) z) - trail (A n) (passed (F.s (χ n)) z)) ∂uniform) atTop (𝓝 0) := by
  have L0 := F.h.L0
  have α0 := F.α0
  obtain ⟨-, Ma, -, Na, -⟩ := Z.mix_ok F.α0
  rw [mix_eq] at Ma Na
  have pK (z : ℝ) : ‖(F.α • p) z‖ ≤ F.α * (Fintype.card r * (F.h.L * F.h.L)) := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg α0]; exact mul_le_mul_of_nonneg_left (Z.le z) α0
  obtain ⟨ρ, hρ⟩ := hm.bddAbove_range
  have hρ' (n : ℕ) : (m n / (F.D₀ + pick (χ n) : ℕ) : ℝ) ≤ ρ := hρ ⟨n, rfl⟩
  have m0 (n : ℕ) : (0:ℝ) ≤ m n / (F.D₀ + pick (χ n) : ℕ) := by positivity
  let f : ℕ → ℝ → ℝ := fun n z => size1 ((m n / (F.D₀ + pick (χ n) : ℕ) : ℝ) • hatOf F.ν (F.s (χ n)) F.h (fun α l β => C n l α β) (passed (F.s (χ n)) z) - trail (A n) (passed (F.s (χ n)) z))
  have meas (n) : AEStronglyMeasurable (f n) uniform :=
    ((StronglyMeasurable.of_discrete (f := fun d : ℕ => size1 ((m n / (F.D₀ + pick (χ n) : ℕ) : ℝ) • hatOf F.ν (F.s (χ n)) F.h (fun α l β => C n l α β) d - trail (A n) d))).comp_measurable (passed_mono (F.s (χ n))).measurable).aestronglyMeasurable
  have bd (n) (z : ℝ) : ‖f n z‖ ≤ Fintype.card r * (Fintype.card r * (ρ * (F.h.L * F.h.L) + F.α * (Fintype.card r * (F.h.L * F.h.L)))) := by
    rw [Real.norm_of_nonneg (size1_nonneg _)]
    refine size1_le fun α β => ?_
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (m0 n)]
      exact mul_le_mul (hρ' n) (hatOf_entry F.ν (F.h0 (χ n)) F.h _ _ α β) (abs_nonneg _) ((m0 n).trans (hρ' n))
    · rw [hA n _ (passed_le _ _)]
      exact (entry_le _ α β).trans (pK _)
  have lim : ∀ᵐ z ∂uniform, Tendsto (fun n => f n z) atTop (𝓝 ((fun _ => (0:ℝ)) z)) := by
    filter_upwards [Z.resp, path_cont Ma Na, inside] with z h1 h2 h3
    have a : Tendsto (fun n => trail (A n) (passed (F.s (χ n)) z)) atTop (𝓝 ((F.α • p) z)) := by
      refine (h2.tendsto.comp (((F.march hp hx).sub hχ).near.shrink z h3)).congr fun n => ?_
      rw [hA n _ (passed_le _ _)]; rfl
    have b : Tendsto (fun n => hatOf F.ν (F.s (χ n)) F.h (fun α l β => C n l α β) (passed (F.s (χ n)) z)) atTop (𝓝 (p z)) := h1
    have c := (size1_cont.tendsto _).comp ((hm.smul b).sub a)
    have e : size1 (F.α • p z - (F.α • p) z) = 0 := by
      rw [Pi.smul_apply, sub_self]; simp [size1]
    rw [e] at c
    exact c
  have := tendsto_integral_of_dominated_convergence (μ := uniform) (fun _ => Fintype.card r * (Fintype.card r * (ρ * (F.h.L * F.h.L) + F.α * (Fintype.card r * (F.h.L * F.h.L))))) meas (integrable_const _) (fun n => Eventually.of_forall (bd n)) lim
  rwa [integral_zero] at this

/-- The distances for the numbers of rows near the given rate. -/
theorem dev_near (F : Floor r Y) (n N : ℕ) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) {m : ℕ} (h0 : F.rows N ≤ m) (hm : m ≤ F.sizes.M N) :
    (F.scene n N x).dev (front hm) C ≤ Real.exp (4 * F.h.b * F.spare) * (F.scene n N x).dev (F.E N) C := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h0
  refine (F.dev_rows n N x hC j hm).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) F.h.b0))) ((F.scene n N x).dev_nonneg C _))
  have : F.rows N + j ≤ F.rows N + F.spare := hm
  exact_mod_cast (show j ≤ F.spare by omega)

include Z in
/-- **One more dimension in the limit.** -/
theorem raise_low [Nonempty r] (t : Sharp F.h) (inv : ∀ N, Rotation.Invariant ((F.σ N).map fr)) {ε : ℝ} (hε : 0 < ε) {m : ℕ → ℕ} (h0 : ∀ n, F.rows (pick (χ n)) ≤ m n) (h1 : ∀ n, m n ≤ F.sizes.M (pick (χ n))) :
    ∀ᶠ n in atTop, F.lev (χ n) (pick (χ n)) x (m n) + (spin q - ε) ≤ F.lev (χ n) (pick (χ n) + 1) x (m n) := by
  have hN : Tendsto (fun n => pick (χ n)) atTop atTop := hp.comp hχ.tendsto_atTop
  have L0 := F.h.L0
  have α0 := F.α0
  obtain ⟨-, Ma, -, Na, -⟩ := Z.mix_ok F.α0
  obtain ⟨L, y⟩ := Z.pair t (fun n => inv (pick (χ n))) F.α0
  rw [mix_eq] at Ma Na y
  set K : ℝ := F.α * (Fintype.card r * (F.h.L * F.h.L)) with hK
  have K0 : 0 ≤ K := by positivity
  have pK (z : ℝ) : ‖(F.α • p) z‖ ≤ K := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg α0]; exact mul_le_mul_of_nonneg_left (Z.le z) α0
  have ex (n) := ascend (k := F.k (χ n)) (c := fun d => (F.α • p) (code (F.s (χ n)) d)) (Na _) fun d hd => Ma (code_next (F.h0 (χ n)) (F.hm (χ n)) hd)
  choose A hA using ex
  let Q : ℕ → Mat r := fun n => of fun α β => trail (A n) (F.k (χ n)) α β - ((∫ z, (trail (A n) (passed (F.s (χ n)) z) * trail (C n) (passed (F.s (χ n)) z)) α β ∂uniform) +
    ∫ z, (trail (C n) (passed (F.s (χ n)) z) * trail (A n) (passed (F.s (χ n)) z)) α β ∂uniform) / 2
  have li : ∀ᵐ z ∂uniform, Tendsto (fun n => trail (C n) (passed (F.s (χ n)) z)) atTop (𝓝 (q z)) := by
    filter_upwards [((F.march hp hx).sub hχ).onto_tendsto (path_cont Z.track.mono Z.track.pos)] with z hz
    refine hz.congr fun n => ?_
    have := Z.cov n _ (passed_le (((F.march hp hx).sub hχ).s n) z)
    rw [mid_eq] at this
    exact this.symm
  let W : Crown r :=
    { k := fun n => F.k (χ n), s := fun n => F.s (χ n), h0 := fun n => F.h0 (χ n), h1 := fun n => F.h1 (χ n), hm := fun n => F.hm (χ n), near := ((F.march hp hx).sub hχ).near
      a := F.α • p, q := q, L := L, y := y, am := Ma, a0 := Na, K := K, aK := pK, A := A, C := C, hA := hA, hC := Z.full, lim := li, Q := Q, hQ := fun _ _ _ => rfl }
  obtain ⟨κ, hκ⟩ := W.low
  -- the cutoff
  have r1 : Tendsto (fun n : ℕ => κ * Real.exp (-(n:ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul κ
    rwa [mul_zero] at this
  have r2 : Tendsto (fun n : ℕ => Real.log ((gauss r).real (cube r (n:ℝ)))) atTop (𝓝 0) := by
    have := (cube_lim r).log one_ne_zero
    rwa [Real.log_one] at this
  have ε8 : 0 < ε / 8 := by linarith
  obtain ⟨R', e1, e2, e3⟩ := ((eventually_ge_atTop 1).and ((r1.eventually (gt_mem_nhds ε8)).and (r2.eventually (lt_mem_nhds (show -(ε / 8) < 0 by linarith))))).exists
  set R : ℝ := (R' : ℝ) with hR
  have R1 : 1 ≤ R := by rw [hR]; exact_mod_cast e1
  set cc : ℝ := Fintype.card r * R ^ 2 with hcc
  set P : ℝ := Fintype.card r * (Fintype.card r * (3 * K)) with hP
  set B : ℝ := dues (Fintype.card r) F.h.L t.toll R K P (F.α + 1) with hB
  -- the defect
  have d2 : Tendsto (fun δ : ℝ => 52 * δ * cc) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => 52 * δ * cc) (𝓝 0) (𝓝 (52 * 0 * cc)) := ((tendsto_id.const_mul 52).mul_const cc)
    rw [mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have d1 : Tendsto (fun δ : ℝ => B * (52 * δ * cc)) (𝓝[>] 0) (𝓝 0) := by
    have := d2.const_mul B
    rwa [mul_zero] at this
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ ∧ δ < 1 / 8 ∧ B * (52 * δ * cc) < ε / 8 ∧ 52 * δ * cc < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num)), d1.eventually (gt_mem_nhds ε8), d2.eventually (gt_mem_nhds zero_lt_one)] with δ h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨δ, δ0, δ1, δ2, δ3⟩ := small.exists
  -- the limits
  have dims : Tendsto (fun n => ((F.D₀ + pick (χ n) : ℕ) : ℝ)) atTop atTop := F.sizes.d_grow.comp hN
  have rate : Tendsto (fun n => (m n / (F.D₀ + pick (χ n) : ℕ) : ℝ)) atTop (𝓝 F.α) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_const_nhds.div_atTop dims (a := (F.spare : ℝ))))
    exact F.rows_rate (h0 n) (h1 n)
  have u1 := (F.drift_lim cc).comp hN
  have u2 : Tendsto (fun n => (F.scene (χ n) (pick (χ n)) x).dev (front (h1 n)) (C n)) atTop (𝓝 0) := by
    have z : Tendsto (fun n => (F.scene (χ n) (pick (χ n)) x).dev (F.E (pick (χ n))) (C n)) atTop (𝓝 0) := Z.dev
    have := z.const_mul (Real.exp (4 * F.h.b * F.spare))
    rw [mul_zero] at this
    exact squeeze_zero (fun n => Scene.dev_nonneg _ _ _) (fun n => dev_near F (χ n) (pick (χ n)) x (Z.full n) (h0 n) (h1 n)) this
  have u3 : Tendsto (fun n => (Fintype.card r * (Fintype.card r * ((R ^ 2 * (1 + Fintype.card r) + 1) / (F.D₀ + pick (χ n) : ℕ))) : ℝ)) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds.div_atTop dims (a := (R ^ 2 * (1 + Fintype.card r) + 1 : ℝ))).const_mul (Fintype.card r : ℝ)).const_mul (Fintype.card r : ℝ)
    rwa [mul_zero, mul_zero] at this
  have u4 := drag_lim Z hA rate
  have total := ((((u1.add_const (52 * δ * cc)).add u2).add u3).add u4).const_mul B
  rw [zero_add, add_zero, add_zero, add_zero] at total
  have ti := ((tight_lim (r := r) δ0).comp (F.sizes.grow.comp hN))
  have tl := ti.log one_ne_zero
  rw [Real.log_one] at tl
  filter_upwards [total.eventually (gt_mem_nhds δ2), u1.eventually (gt_mem_nhds zero_lt_one), rate.eventually (gt_mem_nhds (lt_add_one F.α)), (dims.const_mul_atTop δ0).eventually_ge_atTop cc,
    ti.eventually (lt_mem_nhds zero_lt_one), tl.eventually (lt_mem_nhds (show -(ε / 8) < 0 by linarith)), hκ (ε / 8) ε8 R R1] with n v1 v2 v3 v4 v5 v6 v7
  have cp : 0 < (gauss r).real (cube r R) := cube_pos (by linarith)
  have hT : gauss (Fin (F.D₀ + pick (χ n)) × r) {G | gram G ∈ tight (F.D₀ + pick (χ n)) δ} ≠ 0 := fun h => by
    have : (gauss (Fin (F.D₀ + pick (χ n)) × r)).real {G | gram G ∈ tight (F.D₀ + pick (χ n)) δ} = 0 := by rw [measureReal_def, h, ENNReal.toReal_zero]
    exact v5.ne' this
  have hR' : gauss r (cube r R) ≠ 0 := fun h => by rw [measureReal_def, h, ENNReal.toReal_zero] at cp; exact lt_irrefl _ cp
  have hm' : m n ≤ F.sizes.M (pick (χ n) + 1) := (h1 n).trans (Nat.add_le_add_right (F.rows_next _).1 _)
  have hb (d) (hd : d ≤ F.k (χ n)) (α β : r) : |trail (A n) d α β| ≤ K := by rw [hA n d hd]; exact (entry_le _ α β).trans (pK _)
  have key := F.lev_up inv t (χ n) (pick (χ n)) (h1 n) hm' hx δ0 δ1.le R1 v4 hT hR' (A n) (Q n) (Z.full n) K0 hb le_rfl fun _ _ => rfl
  have pq : size1 (Q n - trail (A n) (F.k (χ n))) ≤ P := size1_le fun α β => by
    rw [Matrix.sub_apply]
    have a := (entry_le (Q n) α β).trans (W.Q_le n).1
    have b := hb _ le_rfl α β
    have c := abs_sub (Q n α β) (trail (A n) (F.k (χ n)) α β)
    change |Q n α β| ≤ 2 * K at a
    linarith
  have δ'0 : (0:ℝ) ≤ ∫ z, size1 ((m n / (F.D₀ + pick (χ n) : ℕ) : ℝ) • hatOf F.ν (F.s (χ n)) F.h (fun α l β => C n l α β) (passed (F.s (χ n)) z) - trail (A n) (passed (F.s (χ n)) z)) ∂uniform :=
    integral_nonneg fun z => size1_nonneg _
  have ls := (F.up (χ n) (pick (χ n)) (m n) hx δ0 δ1.le R1 v4 hT hR' (A n) (Q n)).loss_le (tree (F.h0 (χ n)) (F.h1 (χ n)) (F.hm (χ n)) _) t K0
    δ'0
    ((F.scene (χ n) (pick (χ n)) x).dev_nonneg (C n) (front (h1 n))) pq v3.le v2.le δ3.le
  have ls' := ls.trans v1.le
  have k2 := (sub_le_sub_left ls' _).trans key
  have v5' : (gauss (Fin (F.D₀ + pick (χ n)) × r)).real {G | gram G ∈ tight (F.D₀ + pick (χ n)) δ} ≠ 0 := v5.ne'
  rw [Real.log_mul v5' cp.ne'] at k2
  have v7' : spin q - ε / 8 - κ * Real.exp (-R) ≤ ∫ y, root (gauss r) (F.s (χ n)) (boxed r R) (lode (A n) (Q n) R) y ∂gauss r := v7
  have v6' : -(ε / 8) < Real.log ((gauss (Fin (F.D₀ + pick (χ n)) × r)).real {G | gram G ∈ tight (F.D₀ + pick (χ n)) δ}) := v6
  linarith

/-- The increment of the interpolated log normalizer. -/
def gain (F : Floor r Y) (n N : ℕ) (x : ℕ → ℝ) : ℝ := tilt (F.lev n (N + 1) x) (F.α * (F.D₀ + (N + 1) : ℕ)) - tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ))
end Floor
end Projection.Gibbs
#print axioms Projection.Gibbs.Floor.drag_lim
#print axioms Projection.Gibbs.Floor.dev_near
#print axioms Projection.Gibbs.Floor.raise_low
