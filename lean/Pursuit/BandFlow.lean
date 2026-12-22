import Pursuit.BandTest
import Pursuit.HoistForm
import Pursuit.SceneChord
/-! **The change of the overlaps in a system of rows.** The difference of two overlaps is replaced by
its first order term. The products of first derivatives are replaced by their means, and these by the
path of a linear field. What remains depends on the common depth and one state. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk Projection.Observation

section entries
variable {r : Type} [Fintype r]

theorem size1_add (A B : Mat r) : size1 (A + B) ≤ size1 A + size1 B := by
  simp only [size1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => abs_add_le _ _

theorem size1_le {A : Mat r} {a : ℝ} (h : ∀ α β, |A α β| ≤ a) : size1 A ≤ Fintype.card r * (Fintype.card r * a) := by
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => h α β).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem size1_mul_left {A D : Mat r} {a : ℝ} (h : ∀ α β, |A α β| ≤ a) : size1 (A * D) ≤ Fintype.card r * (a * size1 D) := by
  have one (α : r) : ∑ γ, |(A * D) α γ| ≤ a * size1 D := by
    have : ∑ γ, |(A * D) α γ| ≤ ∑ γ, ∑ β, a * |D β γ| := Finset.sum_le_sum fun γ _ => by
      rw [mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h α β) (abs_nonneg _)
    refine this.trans (le_of_eq ?_)
    rw [Finset.sum_comm, size1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun α _ => one α).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem size1_flip (A : Mat r) : size1 Aᵀ = size1 A := Finset.sum_comm

theorem size1_mul_right {A D : Mat r} {a : ℝ} (h : ∀ α β, |A α β| ≤ a) : size1 (D * A) ≤ Fintype.card r * (a * size1 D) := by
  rw [← size1_flip, transpose_mul, ← size1_flip D]
  exact size1_mul_left fun α β => h β α

/-- Entries of the overlap of two frames. -/
theorem cross_entry [DecidableEq r] {a : Type} [Fintype a] {A B : Matrix a r ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (α β : r) : |(Aᵀ * B) α β| ≤ 1 := by
  have u {D : Matrix a r ℝ} (h : Dᵀ * D = 1) (α : r) : ∑ x, D x α ^ 2 = 1 := by
    have e := congrFun (congrFun h α) α
    simpa only [mul_apply, transpose_apply, one_apply_eq, ← sq] using e
  have one (x : a) : |A x α * B x β| ≤ (A x α ^ 2 + B x β ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (A x α + B x β), sq_nonneg (A x α - B x β)]
  simp only [mul_apply, transpose_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ => one x).trans (le_of_eq ?_))
  rw [← Finset.sum_div, Finset.sum_add_distrib, u hA α, u hB β]; norm_num

/-- The first order term of the difference of the overlaps. -/
def firstOf (z z' : r → ℝ) (R : Mat r) : Mat r := vecMulVec z z' - (1 / 2 : ℝ) • (vecMulVec z z * R) - (1 / 2 : ℝ) • (R * vecMulVec z' z')

theorem firstOf_apply (z z' : r → ℝ) (R : Mat r) (α β : r) : firstOf z z' R α β = z α * z' β - 1 / 2 * ∑ γ, z α * z γ * R γ β - 1 / 2 * ∑ γ, R α γ * (z' γ * z' β) := by
  simp only [firstOf, Matrix.sub_apply, Matrix.smul_apply, mul_apply, vecMulVec_apply, smul_eq_mul]

theorem firstOf_le {z z' : r → ℝ} {R : Mat r} {c : ℝ} (hz : ∀ α, |z α| ≤ c) (hz' : ∀ α, |z' α| ≤ c) (hR : ∀ α β, |R α β| ≤ 1) (α β : r) : |firstOf z z' R α β| ≤ c ^ 2 * (1 + Fintype.card r) := by
  have c0 : 0 ≤ c := (abs_nonneg _).trans (hz α)
  have p {x y : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) : |x * y| ≤ c ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) c0
  have s1 : |∑ γ, z α * z γ * R γ β| ≤ Fintype.card r * c ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => c ^ 2) fun γ _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
    rw [abs_mul]; exact (mul_le_mul (p (hz α) (hz γ)) (hR γ β) (abs_nonneg _) (sq_nonneg _)).trans (mul_one _).le
  have s2 : |∑ γ, R α γ * (z' γ * z' β)| ≤ Fintype.card r * c ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => c ^ 2) fun γ _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
    rw [abs_mul]; exact (mul_le_mul (hR α γ) (p (hz' γ) (hz' β)) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  rw [firstOf_apply]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add (p (hz α) (hz' β)) (le_of_eq (abs_mul _ _)))) (le_of_eq (abs_mul _ _))).trans ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  linarith

/-- The first order term against a matrix. -/
theorem firstOf_pair (a : Mat r) (z z' : r → ℝ) (R : Mat r) :
    ∑ α, ∑ β, firstOf z z' R α β * a α β = bilin z a z' - 1 / 2 * bilin z (a * Rᵀ) z - 1 / 2 * bilin z' (Rᵀ * a) z' := by
  have e1 : ∑ α, ∑ β, (z α * z' β) * a α β = bilin z a z' := Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have e2 : ∑ α, ∑ β, (∑ γ, z α * z γ * R γ β) * a α β = bilin z (a * Rᵀ) z := by
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
  have e3 : ∑ α, ∑ β, (∑ γ, R α γ * (z' γ * z' β)) * a α β = bilin z' (Rᵀ * a) z' := by
    simp only [bilin, mul_apply, transpose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    calc ∑ β, ∑ α, ∑ γ, R α γ * (z' γ * z' β) * a α β = ∑ β, ∑ γ, ∑ α, R α γ * (z' γ * z' β) * a α β := Finset.sum_congr rfl fun β _ => Finset.sum_comm
      _ = ∑ γ, ∑ β, ∑ α, R α γ * (z' γ * z' β) * a α β := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
  rw [← e1, ← e2, ← e3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun β _ => by rw [firstOf_apply]; ring
end entries

namespace Band
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M : ℕ} {a Z : Type} [Fintype a] [Fintype Z] {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
  (S : Band r s M a Z Y U)

/-- The points of the space for two draws. -/
abbrev Two : Type := (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin 2 → S.c.J × U)

/-- The common depth of the two draws. -/
def dep (p : S.Two) : ℕ := S.c.dist (p.2 0).1 (p.2 1).1

theorem dep_le (p : S.Two) : S.dep p ≤ k := Color.Schedule.height S.c.shape _ _

theorem dep_meas {T : Type} [MeasurableSpace T] (g : ℕ → T) : Measurable fun p : S.Two => g (S.dep p) := S.depth_at g 0 1

variable [MeasurableSpace r] [MeasurableSingletonClass r]

variable {z : U → r → ℝ} (mz : ∀ α, Measurable fun u => z u α) {c : ℝ} (hz : ∀ u α, |z u α| ≤ c)

include mz hz

/-- **The terms with one state.** -/
theorem balance (h1 : ∀ i, s i < 1) (hm : StrictMono s) (E : Finset (Fin M)) {P : Mat r} {g₀ g₁ : ℕ → Mat r}
    (hP : ∀ α β, P α β = -(((∫ x, g₀ (passed s x) α β ∂uniform) + ∫ x, g₁ (passed s x) α β ∂uniform) / 2)) :
    S.av E 1 (fun _ x => bilin (z (x 0).2) P (z (x 0).2)) + 1 / 2 * S.av E 2 (fun ω x => bilin (z (x 0).2) (g₀ (S.dep (ω, x))) (z (x 0).2)) +
      1 / 2 * S.av E 2 (fun ω x => bilin (z (x 1).2) (g₁ (S.dep (ω, x))) (z (x 1).2)) = 0 := by
  let φ : r → r → U → ℝ := fun α β t => z t α * z t β
  have mφ (α β) : Measurable (φ α β) := (mz α).mul (mz β)
  have bφ (α β) (t : U) : |φ α β t| ≤ c * c := by
    simp only [φ, abs_mul]
    exact mul_le_mul (hz t α) (hz t β) (abs_nonneg _) ((abs_nonneg _).trans (hz t α))
  choose m h0 h using fun α β => S.depth_one h1 hm E (mφ α β) (bφ α β)
  obtain ⟨Q1, pQ1, a1⟩ := S.joint E 1
  obtain ⟨Q2, pQ2, a2⟩ := S.joint E 2
  -- a sum of products of a function of the depth and of one state
  have two (g : ℕ → Mat r) (l : Fin 2) (hl : ∀ α β, S.av E 2 (fun ω x => g (S.dep (ω, x)) α β * φ α β (x l).2) = (∫ x, g (passed s x) α β ∂uniform) * m α β) :
      S.av E 2 (fun ω x => bilin (z (x l).2) (g (S.dep (ω, x))) (z (x l).2)) = ∑ α, ∑ β, (∫ x, g (passed s x) α β ∂uniform) * m α β := by
    have mg (α β) : Measurable fun p : S.Two => g (S.dep p) α β * φ α β (p.2 l).2 := (S.dep_meas fun d => g d α β).mul ((mφ α β).comp (S.state_at l))
    have bg (α β) (p : S.Two) : |g (S.dep p) α β * φ α β (p.2 l).2| ≤ (∑ i ∈ Finset.range (k + 1), |g i α β|) * (c * c) := by
      rw [abs_mul]
      exact mul_le_mul (Finset.single_le_sum (f := fun i => |g i α β|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (S.dep_le p)))) (bφ α β _) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    have ig (α β) : Integrable (fun p : S.Two => g (S.dep p) α β * φ α β (p.2 l).2) Q2 := Integrable.of_bound (mg α β).aestronglyMeasurable _ (Eventually.of_forall (bg α β))
    have e : (fun (ω : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (x : Fin 2 → S.c.J × U) => bilin (z (x l).2) (g (S.dep (ω, x))) (z (x l).2)) =
        fun ω x => ∑ α, ∑ β, g (S.dep (ω, x)) α β * φ α β (x l).2 :=
      funext fun _ => funext fun x => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [φ]; ring
    have ms : Measurable fun p : S.Two => ∑ α, ∑ β, g (S.dep p) α β * φ α β (p.2 l).2 := Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => mg α β
    have is (α) : Integrable (fun p : S.Two => ∑ β, g (S.dep p) α β * φ α β (p.2 l).2) Q2 := integrable_finsetSum _ fun β _ => ig α β
    rw [e, a2 (fun ω x => ∑ α, ∑ β, g (S.dep (ω, x)) α β * φ α β (x l).2) ms ⟨∑ α, ∑ β, (∑ i ∈ Finset.range (k + 1), |g i α β|) * (c * c), fun ω x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => bg α β (ω, x)))⟩,
      integral_finsetSum _ fun α _ => is α]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun β _ => ig α β]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← hl α β, a2 (fun ω x => g (S.dep (ω, x)) α β * φ α β (x l).2) (mg α β) ⟨_, fun ω x => bg α β (ω, x)⟩]
  have one : S.av E 1 (fun _ x => bilin (z (x 0).2) P (z (x 0).2)) = ∑ α, ∑ β, P α β * m α β := by
    have mg (α β) : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin 1 → S.c.J × U) => φ α β (p.2 0).2 := (mφ α β).comp (S.state_at 0)
    have ig (α β) : Integrable (fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin 1 → S.c.J × U) => P α β * φ α β (p.2 0).2) Q1 :=
      (Integrable.of_bound (mg α β).aestronglyMeasurable (c * c) (Eventually.of_forall fun p => bφ α β _)).const_mul _
    have e : (fun (_ : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (x : Fin 1 → S.c.J × U) => bilin (z (x 0).2) P (z (x 0).2)) = fun _ x => ∑ α, ∑ β, P α β * φ α β (x 0).2 :=
      funext fun _ => funext fun x => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [φ]; ring
    have ms : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin 1 → S.c.J × U) => ∑ α, ∑ β, P α β * φ α β (p.2 0).2 :=
      Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (mg α β).const_mul _
    have is (α) : Integrable (fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin 1 → S.c.J × U) => ∑ β, P α β * φ α β (p.2 0).2) Q1 := integrable_finsetSum _ fun β _ => ig α β
    rw [e, a1 (fun _ x => ∑ α, ∑ β, P α β * φ α β (x 0).2) ms ⟨∑ α, ∑ β, |P α β| * (c * c), fun ω x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bφ α β _) (abs_nonneg _)))⟩,
      integral_finsetSum _ fun α _ => is α]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [integral_finsetSum _ fun β _ => ig α β]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_const_mul, ← h0 α β, a1 (fun _ x => φ α β (x 0).2) (mg α β) ⟨_, fun ω x => bφ α β _⟩]
  rw [one, two g₀ 0 fun α β => (h α β fun d => g₀ d α β).1, two g₁ 1 fun α β => (h α β fun d => g₁ d α β).2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun α _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [hP α β]; ring
omit mz hz
variable {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

/-- The first derivatives of all rows against a matrix of the two states. -/
def rows (E : Finset (Fin M)) (P : U → U → Mat r) (ω : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (x x' : S.c.J × U) : ℝ :=
  ∑ i ∈ E, ∑ α, ∑ β, S.h.f1 α (ω.1.1 i) (S.input i ω x) * P x.2 x'.2 α β * S.h.f1 β (ω.1.1 i) (S.input i ω x')

theorem rows_meas (E : Finset (Fin M)) {P : U → U → Mat r} (mP : ∀ α β, Measurable fun q : U × U => P q.1 q.2 α β) : Measurable fun p : S.Two => S.rows E P p.1 (p.2 0) (p.2 1) := by
  have st : Measurable fun p : S.Two => ((p.2 0).2, (p.2 1).2) := (S.state_at 0).prodMk (S.state_at 1)
  have mp (α β : r) : Measurable fun p : S.Two => P (p.2 0).2 (p.2 1).2 α β := (mP α β).comp st
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => ((S.slope_at i α 0).mul (mp α β)).mul (S.slope_at i β 1)

theorem rows_le (E : Finset (Fin M)) {P : U → U → Mat r} {B : ℝ} (hP : ∀ u u' α β, |P u u' α β| ≤ B) (ω) (x x' : S.c.J × U) :
    |S.rows E P ω x x'| ≤ E.card * (Fintype.card r * (Fintype.card r * (S.h.L * B * S.h.L))) := by
  have L0 := S.h.L0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => (?_ : _ ≤ S.h.L * B * S.h.L)))).trans (le_of_eq ?_))
  · have B0 : 0 ≤ B := (abs_nonneg _).trans (hP x.2 x'.2 α β)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (S.h.f1_le _ _ _) (hP _ _ _ _) (abs_nonneg _) L0) (S.h.f1_le _ _ _) (abs_nonneg _) (mul_nonneg L0 B0)
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

include hC in
/-- **All rows are replaced by their means.** -/
theorem rows_near (t : Sharp S.h) (E : Finset (Fin M)) {P : U → U → Mat r} (mP : ∀ α β, Measurable fun q : U × U => P q.1 q.2 α β) {B : ℝ} (hP : ∀ u u' α β, |P u u' α β| ≤ B) :
    |S.av E 2 (fun ω x => S.rows E P ω (x 0) (x 1)) - E.card * S.av E 2 (fun ω x => ∑ α, ∑ β, P (x 0).2 (x 1).2 α β * S.resp C (S.dep (ω, x)) α β)| ≤
      E.card * (Fintype.card r * (Fintype.card r * (t.toll * (B * S.dev E C)))) := by
  have L0 := S.h.L0
  obtain ⟨Q, hQ, av⟩ := S.joint E 2
  have st : Measurable fun p : S.Two => ((p.2 0).2, (p.2 1).2) := (S.state_at 0).prodMk (S.state_at 1)
  have mp (α β : r) : Measurable fun p : S.Two => P (p.2 0).2 (p.2 1).2 α β := (mP α β).comp st
  let f : Fin M → r → r → S.Two → ℝ := fun i α β p => P (p.2 0).2 (p.2 1).2 α β * (S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 0)) * S.h.f1 β (p.1.1.1 i) (S.input i p.1 (p.2 1)))
  let f' : r → r → S.Two → ℝ := fun α β p => P (p.2 0).2 (p.2 1).2 α β * S.resp C (S.dep p) α β
  have mf (i α β) : Measurable (f i α β) := (mp α β).mul ((S.slope_at i α 0).mul (S.slope_at i β 1))
  have mf' (α β) : Measurable (f' α β) := (mp α β).mul (S.dep_meas fun d => S.resp C d α β)
  have bf (i α β p) : |f i α β p| ≤ B * (S.h.L * S.h.L) := by
    simp only [f, abs_mul]
    exact mul_le_mul (hP _ _ _ _) (mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) L0) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hP (p.2 0).2 (p.2 1).2 α β))
  have bf' (α β p) : |f' α β p| ≤ B * (S.h.L * S.h.L) := by
    simp only [f', abs_mul]
    exact mul_le_mul (hP _ _ _ _) (S.resp_le C _ α β) (abs_nonneg _) ((abs_nonneg _).trans (hP (p.2 0).2 (p.2 1).2 α β))
  have If (i α β) : Integrable (f i α β) Q := Integrable.of_bound (mf i α β).aestronglyMeasurable _ (Eventually.of_forall (bf i α β))
  have If' (α β) : Integrable (f' α β) Q := Integrable.of_bound (mf' α β).aestronglyMeasurable _ (Eventually.of_forall (bf' α β))
  have e1 : (fun p : S.Two => S.rows E P p.1 (p.2 0) (p.2 1)) = fun p => ∑ i ∈ E, ∑ α, ∑ β, f i α β p :=
    funext fun p => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [f]; ring
  have I1 (i α) : Integrable (fun p => ∑ β, f i α β p) Q := integrable_finsetSum _ fun β _ => If i α β
  have I2 (i) : Integrable (fun p => ∑ α, ∑ β, f i α β p) Q := integrable_finsetSum _ fun α _ => I1 i α
  have I1' (α) : Integrable (fun p => ∑ β, f' α β p) Q := integrable_finsetSum _ fun β _ => If' α β
  have a1 : S.av E 2 (fun ω x => S.rows E P ω (x 0) (x 1)) = ∑ i ∈ E, ∑ α, ∑ β, ∫ p, f i α β p ∂Q := by
    rw [av (fun ω x => S.rows E P ω (x 0) (x 1)) (S.rows_meas E mP) ⟨_, fun ω x => S.rows_le E hP ω (x 0) (x 1)⟩]
    refine (congrArg (fun f => ∫ p, f p ∂Q) e1).trans ?_
    rw [integral_finsetSum _ fun i _ => I2 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun α _ => I1 i α]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun β _ => If i α β
  have a2 : S.av E 2 (fun ω x => ∑ α, ∑ β, P (x 0).2 (x 1).2 α β * S.resp C (S.dep (ω, x)) α β) = ∑ α, ∑ β, ∫ p, f' α β p ∂Q := by
    rw [av (fun ω x => ∑ α, ∑ β, P (x 0).2 (x 1).2 α β * S.resp C (S.dep (ω, x)) α β) (Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => mf' α β)
      ⟨∑ _α : r, ∑ _β : r, B * (S.h.L * S.h.L), fun ω x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => bf' α β (ω, x)))⟩]
    refine (integral_finsetSum _ fun α _ => I1' α).trans ?_
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun β _ => If' α β
  have one (i) (hi : i ∈ E) (α β : r) : |∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q| ≤ t.toll * (B * S.dev E C) := by
    have pr : Measurable fun q : Fin 2 → U => (q 0, q 1) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    have mF : Measurable fun q : Fin 2 → U => P (q 0) (q 1) α β := (mP α β).comp pr
    have h := S.row_entry hC t hi α β mF (C₂ := B) fun q => hP _ _ _ _
    change |S.av E 2 (fun ω x => f i α β (ω, x)) - S.av E 2 (fun ω x => f' α β (ω, x))| ≤ _ at h
    rw [av (fun ω x => f i α β (ω, x)) (mf i α β) ⟨_, fun ω x => bf i α β (ω, x)⟩, av (fun ω x => f' α β (ω, x)) (mf' α β) ⟨_, fun ω x => bf' α β (ω, x)⟩] at h
    exact h
  rw [a1, a2, ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => ?_).trans (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul])))
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun β _ => one i hi α β).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))

set_option maxHeartbeats 1000000 in
include mz hz hC in
/-- **The rows and the linear field nearly cancel**, up to the terms with one state. -/
theorem pull (h1 : ∀ i, s i < 1) (hm : StrictMono s) (t : Sharp S.h) (E : Finset (Fin M)) {P L : U → U → Mat r} (mP : ∀ α β, Measurable fun q : U × U => P q.1 q.2 α β)
    (mL : ∀ α β, Measurable fun q : U × U => L q.1 q.2 α β) (hL : ∀ u u' α β, |L u u' α β| ≤ 1) {n η : ℝ} (n0 : 0 < n)
    (near : ∀ u u' α β, |n * P u u' α β - firstOf (z u) (z u') (L u u') α β| ≤ η) {A : ℕ → Mat r} {b : ℝ} (hA : ∀ d ≤ k, ∀ α β, |A d α β| ≤ b)
    {e : ℝ} (he : ∀ p : S.Two, size1 (trail C (S.dep p) - L (p.2 0).2 (p.2 1).2) ≤ S.off C (p.2 0) (p.2 1) + e)
    {δ : ℝ} (hδ : ∫ x, size1 (((E.card / n : ℝ)) • S.resp C (passed s x) - A (passed s x)) ∂uniform ≤ δ) :
    |S.av E 2 (fun ω x => S.rows E P ω (x 0) (x 1) - bilin (z (x 0).2) (A (S.dep (ω, x))) (z (x 1).2)) +
        1 / 2 * S.av E 2 (fun ω x => bilin (z (x 0).2) (A (S.dep (ω, x)) * trail C (S.dep (ω, x))) (z (x 0).2)) +
        1 / 2 * S.av E 2 (fun ω x => bilin (z (x 1).2) (trail C (S.dep (ω, x)) * A (S.dep (ω, x))) (z (x 1).2))| ≤
      E.card / n * (Fintype.card r * (Fintype.card r * (S.h.L * η * S.h.L))) + E.card / n * (Fintype.card r * (Fintype.card r * (t.toll * (c ^ 2 * (1 + Fintype.card r) * S.dev E C)))) +
        c ^ 2 * (1 + Fintype.card r) * δ + c ^ 2 * (Fintype.card r * (b * (S.dev E C + e))) := by
  obtain ⟨u₀⟩ := S.ρ.nonempty_of_neZero
  have n0' := n0.ne'
  set G : ℝ := c ^ 2 * (1 + Fintype.card r) with hG
  have G0 : 0 ≤ G := mul_nonneg (sq_nonneg _) (by positivity)
  let F : U → U → Mat r := fun u u' => firstOf (z u) (z u') (L u u')
  have hF (u u' α β) : |F u u' α β| ≤ G := firstOf_le (hz u) (hz u') (hL u u') α β
  have mF (α β) : Measurable fun q : U × U => F q.1 q.2 α β := by
    have a (α : r) : Measurable fun q : U × U => z q.1 α := (mz α).comp measurable_fst
    have b (α : r) : Measurable fun q : U × U => z q.2 α := (mz α).comp measurable_snd
    simp only [F, firstOf_apply]
    exact (((a α).mul (b β)).sub ((Finset.measurable_fun_sum _ fun γ _ => ((a α).mul (a γ)).mul (mL γ β)).const_mul _)).sub
      ((Finset.measurable_fun_sum _ fun γ _ => (mL α γ).mul ((b γ).mul (b β))).const_mul _)
  have hP (u u' α β) : |P u u' α β| ≤ (G + η) / n := by
    rw [le_div_iff₀ n0]
    have q := (abs_sub_abs_le_abs_sub (n * P u u' α β) (F u u' α β)).trans (near u u' α β)
    rw [abs_mul, abs_of_pos n0] at q
    linarith [hF u u' α β]
  obtain ⟨Q, hQ, av⟩ := S.joint E 2
  have m0 (α : r) : Measurable fun p : S.Two => z (p.2 0).2 α := (mz α).comp (S.state_at 0)
  have m1 (α : r) : Measurable fun p : S.Two => z (p.2 1).2 α := (mz α).comp (S.state_at 1)
  have st : Measurable fun p : S.Two => ((p.2 0).2, (p.2 1).2) := (S.state_at 0).prodMk (S.state_at 1)
  -- the functions
  let X : S.Two → ℝ := fun p => S.rows E P p.1 (p.2 0) (p.2 1)
  let W : S.Two → ℝ := fun p => S.rows E F p.1 (p.2 0) (p.2 1)
  let V : S.Two → ℝ := fun p => bilin (z (p.2 0).2) (A (S.dep p)) (z (p.2 1).2)
  let V0 : S.Two → ℝ := fun p => bilin (z (p.2 0).2) (A (S.dep p) * trail C (S.dep p)) (z (p.2 0).2)
  let V1 : S.Two → ℝ := fun p => bilin (z (p.2 1).2) (trail C (S.dep p) * A (S.dep p)) (z (p.2 1).2)
  let K : S.Two → ℝ := fun p => ∑ α, ∑ β, F (p.2 0).2 (p.2 1).2 α β * S.resp C (S.dep p) α β
  let H : S.Two → ℝ := fun p => size1 (((E.card / n : ℝ)) • S.resp C (S.dep p) - A (S.dep p))
  let O : S.Two → ℝ := fun p => S.off C (p.2 0) (p.2 1)
  have mX : Measurable X := S.rows_meas E mP
  have mW : Measurable W := S.rows_meas E mF
  have mV : Measurable V := bilin_meas m0 m1 fun α β => S.dep_meas fun d => A d α β
  have mV0 : Measurable V0 := bilin_meas m0 m0 fun α β => S.dep_meas fun d => (A d * trail C d) α β
  have mV1 : Measurable V1 := bilin_meas m1 m1 fun α β => S.dep_meas fun d => (trail C d * A d) α β
  have mFp (α β) : Measurable fun p : S.Two => F (p.2 0).2 (p.2 1).2 α β := (mF α β).comp st
  have mK : Measurable K := Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (mFp α β).mul (S.dep_meas fun d => S.resp C d α β)
  have mH : Measurable H := S.dep_meas fun d => size1 (((E.card / n : ℝ)) • S.resp C d - A d)
  have mO : Measurable O := by
    refine Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => Measurable.abs ((S.dep_meas fun d => trail C d α β).sub ?_)
    simp only [mul_apply, transpose_apply]
    exact Finset.measurable_fun_sum _ fun x _ => ((S.F_meas x α).comp (S.state_at 0)).mul ((S.F_meas x β).comp (S.state_at 1))
  -- functions of the depth are bounded
  have cap (g : ℕ → ℝ) (p : S.Two) : |g (S.dep p)| ≤ ∑ i ∈ Finset.range (k + 1), |g i| :=
    Finset.single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (S.dep_le p)))
  have bX (p) : |X p| ≤ _ := S.rows_le E hP p.1 (p.2 0) (p.2 1)
  have bW (p) : |W p| ≤ _ := S.rows_le E hF p.1 (p.2 0) (p.2 1)
  have bbil (g : ℕ → Mat r) (i j : Fin 2) (p : S.Two) : |bilin (z (p.2 i).2) (g (S.dep p)) (z (p.2 j).2)| ≤ c ^ 2 * ∑ i ∈ Finset.range (k + 1), |size1 (g i)| :=
    (bilin_le (hz _) (hz _) _).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (cap (fun d => size1 (g d)) p)) (sq_nonneg _))
  have bK (p) : |K p| ≤ Fintype.card r * (Fintype.card r * (G * (S.h.L * S.h.L))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => (?_ : _ ≤ G * (S.h.L * S.h.L)))).trans (le_of_eq (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
    rw [abs_mul]; exact mul_le_mul (hF _ _ _ _) (S.resp_le C _ α β) (abs_nonneg _) G0
  have bO (p) : |O p| ≤ Fintype.card r * (Fintype.card r * 2) := by
    rw [abs_of_nonneg (S.off_nonneg _ _)]
    refine size1_le (A := trail C (S.c.dist (p.2 0).1 (p.2 1).1) - (S.F (p.2 0).2)ᵀ * S.F (p.2 1).2) fun α β => ?_
    have q1 := Scene.trail_entry hC (S.c.dist (p.2 0).1 (p.2 1).1) α β
    have q2 := cross_entry (S.unit (p.2 0).2) (S.unit (p.2 1).2) α β
    exact (abs_sub _ _).trans ((add_le_add q1 q2).trans (by norm_num))
  have I {f : S.Two → ℝ} (m : Measurable f) {B : ℝ} (h : ∀ p, |f p| ≤ B) : Integrable f Q := Integrable.of_bound m.aestronglyMeasurable B (Eventually.of_forall h)
  have IX := I mX bX
  have IW := I mW bW
  have IV := I mV (bbil A 0 1)
  have IV0 := I mV0 (bbil (fun d => A d * trail C d) 0 0)
  have IV1 := I mV1 (bbil (fun d => trail C d * A d) 1 1)
  have IK := I mK bK
  have IH := I mH (cap fun d => size1 (((E.card / n : ℝ)) • S.resp C d - A d))
  have IO := I mO bO
  -- the averages
  have aXV : S.av E 2 (fun ω x => S.rows E P ω (x 0) (x 1) - bilin (z (x 0).2) (A (S.dep (ω, x))) (z (x 1).2)) = ∫ p, X p ∂Q - ∫ p, V p ∂Q := by
    rw [← integral_sub IX IV]
    exact av (fun ω x => X (ω, x) - V (ω, x)) (mX.sub mV) ⟨_, fun ω x => (abs_sub _ _).trans (add_le_add (bX (ω, x)) (bbil A 0 1 (ω, x)))⟩
  have aV0 : S.av E 2 (fun ω x => bilin (z (x 0).2) (A (S.dep (ω, x)) * trail C (S.dep (ω, x))) (z (x 0).2)) = ∫ p, V0 p ∂Q :=
    av (fun ω x => V0 (ω, x)) mV0 ⟨_, fun ω x => bbil (fun d => A d * trail C d) 0 0 (ω, x)⟩
  have aV1 : S.av E 2 (fun ω x => bilin (z (x 1).2) (trail C (S.dep (ω, x)) * A (S.dep (ω, x))) (z (x 1).2)) = ∫ p, V1 p ∂Q :=
    av (fun ω x => V1 (ω, x)) mV1 ⟨_, fun ω x => bbil (fun d => trail C d * A d) 1 1 (ω, x)⟩
  have aW : S.av E 2 (fun ω x => S.rows E F ω (x 0) (x 1)) = ∫ p, W p ∂Q := av (fun ω x => W (ω, x)) mW ⟨_, fun ω x => bW (ω, x)⟩
  have aK : S.av E 2 (fun ω x => ∑ α, ∑ β, F (x 0).2 (x 1).2 α β * S.resp C (S.dep (ω, x)) α β) = ∫ p, K p ∂Q := av (fun ω x => K (ω, x)) mK ⟨_, fun ω x => bK (ω, x)⟩
  have aO : S.dev E C = ∫ p, O p ∂Q := av (fun ω x => O (ω, x)) mO ⟨_, fun ω x => bO (ω, x)⟩
  have aH : ∫ p, H p ∂Q ≤ δ := by
    refine le_trans (le_of_eq ?_) hδ
    rw [← S.depth_av h1 hm E fun d => size1 (((E.card / n : ℝ)) • S.resp C d - A d)]
    exact (av (fun ω x => H (ω, x)) mH ⟨_, fun ω x => cap (fun d => size1 (((E.card / n : ℝ)) • S.resp C d - A d)) (ω, x)⟩).symm
  -- pointwise bounds
  have card0 : (0:ℝ) ≤ E.card := Nat.cast_nonneg _
  have p1 (p) : |X p - n⁻¹ * W p| ≤ E.card * (Fintype.card r * (Fintype.card r * (S.h.L * (η / n) * S.h.L))) := by
    have e : X p - n⁻¹ * W p = S.rows E (fun u u' => P u u' - n⁻¹ • F u u') p.1 (p.2 0) (p.2 1) := by
      simp only [X, W, rows, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    rw [e]
    refine S.rows_le E (fun u u' α β => ?_) _ _ _
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, le_div_iff₀ n0]
    have q := near u u' α β
    calc |P u u' α β - n⁻¹ * F u u' α β| * n = |(P u u' α β - n⁻¹ * F u u' α β) * n| := by rw [abs_mul, abs_of_pos n0]
      _ = |n * P u u' α β - F u u' α β| := by congr 1; field_simp
      _ ≤ η := q
  have b0 : 0 ≤ Fintype.card r * b := by
    rcases isEmpty_or_nonempty r with h | ⟨⟨α⟩⟩
    · simp
    · exact mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hA 0 (Nat.zero_le _) α α))
  have p2 (p) : |E.card / n * K p - (V p - 1 / 2 * V0 p - 1 / 2 * V1 p)| ≤ G * H p + c ^ 2 * (Fintype.card r * (b * (O p + e))) := by
    set R := L (p.2 0).2 (p.2 1).2 with hR
    set D := trail C (S.dep p) with hD
    have hD' : Dᵀ = D := trail_flip C _
    have id := firstOf_pair (A (S.dep p)) (z (p.2 0).2) (z (p.2 1).2) R
    have s1 : E.card / n * K p - ∑ α, ∑ β, F (p.2 0).2 (p.2 1).2 α β * A (S.dep p) α β = ∑ α, ∑ β, F (p.2 0).2 (p.2 1).2 α β * (((E.card / n : ℝ)) • S.resp C (S.dep p) - A (S.dep p)) α β := by
      simp only [K, Finset.mul_sum, ← Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have s2 : |∑ α, ∑ β, F (p.2 0).2 (p.2 1).2 α β * (((E.card / n : ℝ)) • S.resp C (S.dep p) - A (S.dep p)) α β| ≤ G * H p := by
      simp only [H, size1, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_))
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hF _ _ _ _) (abs_nonneg _)
    have hAd := hA _ (S.dep_le p)
    have sz : size1 (D - R) ≤ O p + e := he p
    have k0 : |bilin (z (p.2 0).2) (A (S.dep p) * D) (z (p.2 0).2) - bilin (z (p.2 0).2) (A (S.dep p) * Rᵀ) (z (p.2 0).2)| ≤ c ^ 2 * (Fintype.card r * (b * (O p + e))) := by
      rw [← bilin_sub, ← Matrix.mul_sub]
      refine (bilin_le (hz _) (hz _) _).trans (mul_le_mul_of_nonneg_left ((size1_mul_left hAd).trans ?_) (sq_nonneg _))
      have f : size1 (D - Rᵀ) = size1 (D - R) := by rw [← size1_flip (D - R), transpose_sub, hD']
      rw [f, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left sz b0
    have k1 : |bilin (z (p.2 1).2) (D * A (S.dep p)) (z (p.2 1).2) - bilin (z (p.2 1).2) (Rᵀ * A (S.dep p)) (z (p.2 1).2)| ≤ c ^ 2 * (Fintype.card r * (b * (O p + e))) := by
      rw [← bilin_sub, ← Matrix.sub_mul]
      refine (bilin_le (hz _) (hz _) _).trans (mul_le_mul_of_nonneg_left ((size1_mul_right hAd).trans ?_) (sq_nonneg _))
      have f : size1 (D - Rᵀ) = size1 (D - R) := by rw [← size1_flip (D - R), transpose_sub, hD']
      rw [f, ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left sz b0
    have tot : E.card / n * K p - (V p - 1 / 2 * V0 p - 1 / 2 * V1 p) = ∑ α, ∑ β, F (p.2 0).2 (p.2 1).2 α β * (((E.card / n : ℝ)) • S.resp C (S.dep p) - A (S.dep p)) α β +
        (1 / 2 * (bilin (z (p.2 0).2) (A (S.dep p) * D) (z (p.2 0).2) - bilin (z (p.2 0).2) (A (S.dep p) * Rᵀ) (z (p.2 0).2)) +
          1 / 2 * (bilin (z (p.2 1).2) (D * A (S.dep p)) (z (p.2 1).2) - bilin (z (p.2 1).2) (Rᵀ * A (S.dep p)) (z (p.2 1).2))) := by
      rw [← s1]
      change _ = E.card / n * K p - ∑ α, ∑ β, firstOf (z (p.2 0).2) (z (p.2 1).2) R α β * A (S.dep p) α β + _
      rw [id]
      simp only [V, V0, V1]; ring
    rw [tot]
    refine (abs_add_le _ _).trans (add_le_add s2 ((abs_add_le _ _).trans ?_))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    linarith
  -- the total
  have i1 := norm_integral_le_of_norm_le_const (μ := Q) (f := fun p => X p - n⁻¹ * W p) (Eventually.of_forall p1)
  rw [probReal_univ, mul_one, integral_sub IX (IW.const_mul _), integral_const_mul, Real.norm_eq_abs] at i1
  have IV2 : Integrable (fun p => V p - 1 / 2 * V0 p) Q := IV.sub (IV0.const_mul _)
  have IVV : Integrable (fun p => V p - 1 / 2 * V0 p - 1 / 2 * V1 p) Q := IV2.sub (IV1.const_mul _)
  have IB : Integrable (fun p => G * H p + c ^ 2 * (Fintype.card r * (b * (O p + e)))) Q := (IH.const_mul G).add ((((IO.add (integrable_const e)).const_mul b).const_mul _).const_mul _)
  have i2 := norm_integral_le_of_norm_le IB (f := fun p => E.card / n * K p - (V p - 1 / 2 * V0 p - 1 / 2 * V1 p)) (Eventually.of_forall p2)
  have eB : ∫ p, (G * H p + c ^ 2 * (Fintype.card r * (b * (O p + e)))) ∂Q = G * ∫ p, H p ∂Q + c ^ 2 * (Fintype.card r * (b * (S.dev E C + e))) := by
    have J1 : Integrable (fun p => O p + e) Q := IO.add (integrable_const e)
    have J2 : Integrable (fun p => c ^ 2 * (Fintype.card r * (b * (O p + e)))) Q := ((J1.const_mul b).const_mul _).const_mul _
    rw [integral_add (IH.const_mul G) J2, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_add IO (integrable_const e), integral_const, probReal_univ, one_smul, aO]
  rw [eB, integral_sub (IK.const_mul _) IVV, integral_const_mul, integral_sub IV2 (IV1.const_mul _), integral_sub IV (IV0.const_mul _), integral_const_mul, integral_const_mul, Real.norm_eq_abs] at i2
  have i3 := S.rows_near hC t E mF hF
  rw [aW, aK] at i3
  have i4 : |n⁻¹ * ∫ p, W p ∂Q - E.card / n * ∫ p, K p ∂Q| ≤ E.card / n * (Fintype.card r * (Fintype.card r * (t.toll * (G * S.dev E C)))) := by
    have e : n⁻¹ * ∫ p, W p ∂Q - E.card / n * ∫ p, K p ∂Q = n⁻¹ * (∫ p, W p ∂Q - E.card * ∫ p, K p ∂Q) := by ring
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr n0)]
    exact (mul_le_mul_of_nonneg_left i3 (inv_pos.mpr n0).le).trans (le_of_eq (by ring))
  rw [aXV, aV0, aV1]
  have f1 : (E.card : ℝ) * (Fintype.card r * (Fintype.card r * (S.h.L * (η / n) * S.h.L))) = E.card / n * (Fintype.card r * (Fintype.card r * (S.h.L * η * S.h.L))) := by ring
  rw [f1] at i1
  have f2 : G * ∫ p, H p ∂Q ≤ G * δ := mul_le_mul_of_nonneg_left aH G0
  rw [abs_le] at i1 i2 i4 ⊢
  constructor <;> linarith [i1.1, i1.2, i2.1, i2.2, i4.1, i4.2]
end Band
end Projection.Gibbs
#print axioms Projection.Gibbs.Band.rows_near
#print axioms Projection.Gibbs.Band.pull
#print axioms Projection.Gibbs.Band.balance
