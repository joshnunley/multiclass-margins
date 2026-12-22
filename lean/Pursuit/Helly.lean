import Pursuit.PairRule
import Pursuit.ClockPath
import Pursuit.ClockRefine
import Pursuit.PathBound
import Pursuit.RightLimits
import Pursuit.PriceOrder
import Mathlib.Topology.Algebra.Module.Cardinality
/-! **A selection theorem for increasing matrix functions.** A bounded sequence of increasing functions
with values in the positive semidefinite matrices has a subsequence that converges almost
everywhere to an increasing function that is continuous from the right. -/
open MeasureTheory Set Filter Matrix
open scoped Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered Projection.Observation Projection.Clock

/-- The right limit along the rationals. -/
def descend (g : ℚ → ℝ) (x : ℝ) : ℝ := ⨅ d : {d : ℚ // x < d}, g d

section scalar
variable {g : ℚ → ℝ} {K : ℝ} (hK : ∀ d, |g d| ≤ K)
include hK

theorem descend_bdd (x : ℝ) : BddBelow (range fun d : {d : ℚ // x < d} => g d) := ⟨-K, by rintro _ ⟨d, rfl⟩; exact (abs_le.mp (hK d)).1⟩

omit hK in
theorem descend_ne (x : ℝ) : Nonempty {d : ℚ // x < d} := by
  obtain ⟨d, hd⟩ := exists_rat_gt x
  exact ⟨⟨d, hd⟩⟩

theorem descend_le {x : ℝ} {d : ℚ} (h : x < d) : descend g x ≤ g d := ciInf_le (descend_bdd hK x) (⟨d, h⟩ : {d : ℚ // x < d})

theorem descend_mono : Monotone (descend g) := fun x y h => by
  have := descend_ne y
  exact le_ciInf fun d => descend_le hK (h.trans_lt d.2)

theorem descend_right (x : ℝ) : ContinuousWithinAt (descend g) (Ioi x) x := by
  have ne := descend_ne x
  rw [ContinuousWithinAt, tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact ha.trans_le (descend_mono hK (le_of_lt hy))
  · obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt ha
    filter_upwards [Ioo_mem_nhdsGT d.2] with y hy
    exact (descend_le hK hy.2).trans_lt hd

/-- Convergence at the points of continuity of the limit. -/
theorem descend_tendsto {f : ℕ → ℝ → ℝ} (hf : ∀ n, Monotone (f n)) (h : ∀ d : ℚ, Tendsto (fun n => f n d) atTop (𝓝 (g d))) {x : ℝ} (hx : ContinuousAt (descend g) x) :
    Tendsto (fun n => f n x) atTop (𝓝 (descend g x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨y, hy, hay⟩ : ∃ y < x, a < descend g y := by
      have e := (hx.eventually (lt_mem_nhds ha)).filter_mono (nhdsWithin_le_nhds (s := Iio x))
      obtain ⟨y, h1, h2⟩ := (e.and self_mem_nhdsWithin).exists
      exact ⟨y, h2, h1⟩
    obtain ⟨d, h1, h2⟩ := exists_rat_btwn hy
    filter_upwards [(h d).eventually (lt_mem_nhds (hay.trans_le (descend_le hK h1)))] with n hn
    exact hn.trans_le (hf n h2.le)
  · have ne := descend_ne x
    obtain ⟨d, hd⟩ := exists_lt_of_ciInf_lt ha
    filter_upwards [(h d).eventually (gt_mem_nhds hd)] with n hn
    exact (hf n d.2.le).trans_lt hn
end scalar

variable {r : Type} [Fintype r] [DecidableEq r]

/-- The quadratic form. -/
def quad (v : r → ℝ) (A : Mat r) : ℝ := v ⬝ᵥ (A *ᵥ v)

omit [DecidableEq r] in
theorem quad_cont (v : r → ℝ) : Continuous (quad v) := by
  unfold quad dotProduct mulVec dotProduct
  fun_prop

omit [DecidableEq r] in
theorem quad_sub (v : r → ℝ) (A B : Mat r) : quad v (A - B) = quad v A - quad v B := by simp [quad, sub_mulVec, dotProduct_sub]

omit [DecidableEq r] in
theorem quad_mono (v : r → ℝ) : Monotone (quad (r := r) v) := fun A B h => by
  have p := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg v
  have e : 0 ≤ quad v (B - A) := p
  rw [quad_sub] at e
  linarith

theorem quad_le (v : r → ℝ) (A : Mat r) : |quad v A| ≤ ‖WithLp.toLp 2 v‖ ^ 2 * ‖A‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 (A *ᵥ v))
  have e : inner ℝ (WithLp.toLp 2 v) (WithLp.toLp 2 (A *ᵥ v)) = quad v A := by
    rw [quad, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct_comm]
  have n := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  rw [e] at h
  refine h.trans ?_
  rw [sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left (n.trans_eq ?_) (norm_nonneg _)
  rw [mul_comm]

/-- A symmetric matrix from its quadratic form. -/
def restore (F : (r → ℝ) → ℝ) : Mat r := of fun i j => (F (Pi.single i 1 + Pi.single j 1) - F (Pi.single i 1) - F (Pi.single j 1)) / 2

theorem restore_quad {A : Mat r} (h : Aᵀ = A) : restore (fun v => quad v A) = A := by
  ext i j
  have s : A j i = A i j := congrFun (congrFun h i) j
  simp only [restore, of_apply, quad, mulVec_add, dotProduct_add, add_dotProduct, mulVec_single, single_dotProduct, MulOpposite.op_one, one_smul, one_mul, col_apply]
  rw [s]; ring

omit [Fintype r] in
theorem restore_cont : Continuous (restore (r := r)) := by
  unfold restore
  refine continuous_matrix fun i j => ?_
  simp only [of_apply]
  fun_prop

/-- **Selection.** -/
theorem helly {f : ℕ → ℝ → Mat r} (hf : ∀ n, Monotone (f n)) (h0 : ∀ n x, 0 ≤ f n x) {K : ℝ} (hK : ∀ n x, ‖f n x‖ ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ p : ℝ → Mat r, Path p ∧ Monotone p ∧ Right p ∧ (∀ x, 0 ≤ p x) ∧ (∀ x, ‖p x‖ ≤ K) ∧ ∀ᵐ x ∂uniform, Tendsto (fun n => f (φ n) x) atTop (𝓝 (p x)) := by
  have pr : ProperSpace (Mat r) := FiniteDimensional.proper ℝ _
  have oc : OrderClosedTopology (Mat r) := cone_closed
  have cpt : IsCompact (univ.pi fun _ : ℚ => Metric.closedBall (0 : Mat r) K) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨G, hG, φ, hφ, t⟩ := cpt.tendsto_subseq (x := fun n (d : ℚ) => f n d) fun n d _ => by simpa using hK n d
  have td (d : ℚ) : Tendsto (fun n => f (φ n) d) atTop (𝓝 (G d)) := (tendsto_pi_nhds.mp t) d
  have GK (d : ℚ) : ‖G d‖ ≤ K := by simpa using hG d (mem_univ d)
  have Gm : Monotone G := fun a b h => le_of_tendsto_of_tendsto' (td a) (td b) fun n => hf _ (by exact_mod_cast h)
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 0)
  -- the quadratic forms
  have qK (v : r → ℝ) (d : ℚ) : |quad v (G d)| ≤ ‖WithLp.toLp 2 v‖ ^ 2 * K := (quad_le v _).trans (mul_le_mul_of_nonneg_left (GK d) (sq_nonneg _))
  let F : ℝ → (r → ℝ) → ℝ := fun x v => descend (fun d => quad v (G d)) x
  let p : ℝ → Mat r := fun x => restore (F x)
  have sy (n : ℕ) (x : ℝ) : (f n x)ᵀ = f n x := by simpa using (nonneg_iff_posSemidef.mp (h0 n x)).isHermitian.eq
  have conv : ∀ᵐ x ∂uniform, Tendsto (fun n => f (φ n) x) atTop (𝓝 (p x)) := by
    -- finitely many vectors are enough
    let V : r ⊕ (r × r) → r → ℝ := Sum.elim (fun i => Pi.single i 1) fun q => Pi.single q.1 1 + Pi.single q.2 1
    have c : ∀ᵐ x ∂uniform, ∀ q, ContinuousAt (descend fun d => quad (V q) (G d)) x := ae_all_iff.mpr fun q => continuity (descend_mono (qK _))
    filter_upwards [c] with x hx
    have t (q) : Tendsto (fun n => quad (V q) (f (φ n) x)) atTop (𝓝 (F x (V q))) :=
      descend_tendsto (qK _) (f := fun n y => quad (V q) (f (φ n) y)) (fun n _ _ h => quad_mono _ (hf _ h)) (fun d => ((quad_cont _).tendsto _).comp (td d)) (hx q)
    have e (n : ℕ) : f (φ n) x = restore fun v => quad v (f (φ n) x) := (restore_quad (sy _ _)).symm
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have u := (((t (.inr (i, j))).sub (t (.inl i))).sub (t (.inl j))).div_const 2
    refine u.congr fun n => ?_
    have := congrFun (congrFun (e n) i) j
    rw [this]; rfl
  have right (x : ℝ) : ContinuousWithinAt p (Ioi x) x := by
    refine restore_cont.continuousAt.comp_continuousWithinAt ?_
    exact tendsto_pi_nhds.mpr fun v => descend_right (qK v) x
  -- the good points are dense
  let D : Set ℝ := {x | Tendsto (fun n => f (φ n) x) atTop (𝓝 (p x))}
  have cv (q : ℝ) (hq : ∀ v ∈ (range fun i : r => (Pi.single i 1 : r → ℝ)) ∪ range fun q : r × r => (Pi.single q.1 1 + Pi.single q.2 1 : r → ℝ), ContinuousAt (fun x => F x v) q) : q ∈ D := by
    have t (v) (hv : v ∈ (range fun i : r => (Pi.single i 1 : r → ℝ)) ∪ range fun q : r × r => (Pi.single q.1 1 + Pi.single q.2 1 : r → ℝ)) : Tendsto (fun n => quad v (f (φ n) q)) atTop (𝓝 (F q v)) :=
      descend_tendsto (qK _) (f := fun n y => quad v (f (φ n) y)) (fun n _ _ h => quad_mono _ (hf _ h)) (fun d => ((quad_cont _).tendsto _).comp (td d)) (hq v hv)
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have u := (((t _ (.inr ⟨(i, j), rfl⟩)).sub (t _ (.inl ⟨i, rfl⟩))).sub (t _ (.inl ⟨j, rfl⟩))).div_const 2
    refine u.congr fun n => ?_
    have := congrFun (congrFun (restore_quad (sy (φ n) q)).symm i) j
    rw [this]; rfl
  have cD : Dᶜ.Countable := by
    have fin : ((range fun i : r => (Pi.single i 1 : r → ℝ)) ∪ range fun q : r × r => (Pi.single q.1 1 + Pi.single q.2 1 : r → ℝ)).Countable := ((finite_range _).union (finite_range _)).countable
    refine (fin.biUnion fun v _ => (descend_mono (qK v)).countable_not_continuousAt).mono fun x hx => ?_
    by_contra hn
    refine hx (cv x fun v hv => ?_)
    by_contra hc
    exact hn (mem_biUnion hv hc)
  have near (x y : ℝ) (h : x < y) : ∃ z ∈ D, x < z ∧ z < y := by
    have d := Set.Countable.dense_compl ℝ cD
    rw [compl_compl] at d
    obtain ⟨z, hz, h1⟩ := d.exists_between h
    exact ⟨z, hz, h1.1, h1.2⟩
  have fr (x : ℝ) : ∃ᶠ z in 𝓝[>] x, z ∈ D := by
    intro hn
    obtain ⟨u, hu, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
    obtain ⟨z, hz, h1, h2⟩ := near x u hu
    exact hb ⟨h1, h2⟩ hz
  have pos (x : ℝ) : 0 ≤ p x := by
    refine (isClosed_Ici (a := (0 : Mat r))).mem_of_frequently_of_tendsto ((fr x).mono fun z hz => ?_) (right x)
    exact ge_of_tendsto' hz fun n => h0 _ _
  have cap (x : ℝ) : ‖p x‖ ≤ K := by
    have cl : IsClosed {A : Mat r | ‖A‖ ≤ K} := isClosed_le continuous_norm continuous_const
    refine cl.mem_of_frequently_of_tendsto ((fr x).mono fun z hz => ?_) (right x)
    exact le_of_tendsto' (tendsto_norm.comp hz) fun n => hK _ _
  have mono : Monotone p := by
    have up {x y : ℝ} (hx : x ∈ D) (hy : y ∈ D) (h : x ≤ y) : p x ≤ p y := le_of_tendsto_of_tendsto' hx hy fun n => hf _ h
    have a1 {x y : ℝ} (hx : x ∈ D) (h : x ≤ y) : p x ≤ p y := by
      refine (isClosed_Ici (a := p x)).mem_of_frequently_of_tendsto (((fr y).and_eventually self_mem_nhdsWithin).mono fun z hz => ?_) (right y)
      exact up hx hz.1 (h.trans (le_of_lt hz.2))
    refine monotone_iff_forall_lt.mpr fun x y h => ?_
    refine (isClosed_Iic (a := p y)).mem_of_frequently_of_tendsto (((fr x).and_eventually (Ioo_mem_nhdsGT h)).mono fun z hz => ?_) (right x)
    exact a1 hz.1 hz.2.2.le
  have meas : StronglyMeasurable p := by
    have e : p = fun x => ∑ i, ∑ j, p x i j • (Matrix.single i j (1:ℝ) : Mat r) := by
      funext x
      conv_lhs => rw [matrix_eq_sum_single (p x)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e]
    refine Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
    have m (v : r → ℝ) : Measurable fun x => F x v := (descend_mono (qK v)).measurable
    have ent : Measurable fun x => p x i j := (((m _).sub (m _)).sub (m _)).div_const 2
    exact ent.stronglyMeasurable.smul_const _
  exact ⟨φ, hφ, p, ⟨meas, K, K0, fun x _ => cap x⟩, mono, fun x _ => right x, pos, cap, conv⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.helly
