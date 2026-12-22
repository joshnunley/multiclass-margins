import Pursuit.StirMake
/-! **A sequence of finite systems.** The perturbations run through all products of kernels. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ}

omit [DecidableEq r] in
/-- A kernel is at most its value at two states that agree. -/
theorem spins_le {N : ℕ} [DecidableEq r] {A B : Matrix (Fin N) r ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (l : List (Name r)) : |spins l (overlap A B)| ≤ spins l (1 : Mat r) := by
  obtain ⟨κ, _, v, -, e⟩ := spins_gram (S := Bool) (F := fun b => if b then A else B) (fun _ _ => measurable_of_countable _) l
  have a := e true true
  have b := e false false
  have c := e true false
  simp only [if_true, Bool.false_eq_true, if_false] at a b c
  rw [show overlap A A = 1 from hA] at a
  rw [show overlap B B = 1 from hB] at b
  have q : |∑ i, v true i * v false i| ≤ ∑ i, (v true i * v true i + v false i * v false i) / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    nlinarith [sq_nonneg (|v true i| - |v false i|), abs_mul_abs_self (v true i), abs_mul_abs_self (v false i)]
  rw [c]
  refine q.trans (le_of_eq ?_)
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← a, ← b]; ring

theorem mono_le (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {N : ℕ} {A B : Matrix (Fin N) r ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) (l : List (Name r)) {d : ℕ} (hd : d ≤ k) :
    |mono l (overlap A B, code s d)| ≤ peak s l := by
  rw [mono_split, abs_mul, abs_of_nonneg (pow_nonneg (code_nonneg h0 d) _)]
  exact mul_le_mul (pow_le_pow_left₀ (code_nonneg h0 d) (code_mono h0 hm hd (show k ≤ k from le_rfl) hd) _) (spins_le hA hB l) (abs_nonneg _) (pow_nonneg (code_nonneg h0 k) _)

/-- The products of kernels that do not vanish. -/
def Good (r : Type) [Fintype r] [DecidableEq r] (s : Fin k → ℝ) : Type := {l : List (Name r) // 0 < peak s l}

instance : Countable (Good r s) := by
  unfold Good
  infer_instance

instance : Nonempty (Good r s) := ⟨⟨[], by simp [peak, trees, spins, mono]⟩⟩

/-- A list of all of them. -/
def names (r : Type) [Fintype r] [DecidableEq r] (s : Fin k → ℝ) : ℕ → Good r s := (exists_surjective_nat (Good r s)).choose

theorem names_all (l : Good r s) : ∃ e, names r s e = l := (exists_surjective_nat (Good r s)).choose_spec l

/-- The weight of a product of kernels. The weights are summable, also after multiplication by the
bound for the derivative. -/
def heft (r : Type) [Fintype r] [DecidableEq r] (s : Fin k → ℝ) (j : ℕ) : ℝ := (1 / 2) ^ j * (1 + steep (names r s j).1 / peak s (names r s j).1)⁻¹

theorem heft_den (j : ℕ) : 1 ≤ 1 + steep (names r s j).1 / peak s (names r s j).1 := le_add_of_nonneg_right (div_nonneg (steep_nonneg _) (names r s j).2.le)

theorem heft_pos (j : ℕ) : 0 < heft r s j := mul_pos (by positivity) (inv_pos.mpr (one_pos.trans_le (heft_den j)))

theorem heft_le (j : ℕ) : heft r s j ≤ (1 / 2) ^ j := mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (heft_den j))

theorem heft_steep (j : ℕ) : heft r s j / peak s (names r s j).1 * steep (names r s j).1 ≤ (1 / 2) ^ j := by
  have h := heft_den (r := r) (s := s) j
  have p : 0 < peak s (names r s j).1 := (names r s j).2
  have e : heft r s j / peak s (names r s j).1 * steep (names r s j).1 = (1 / 2) ^ j * (steep (names r s j).1 / peak s (names r s j).1 / (1 + steep (names r s j).1 / peak s (names r s j).1)) := by
    rw [heft]; ring
  rw [e]
  refine mul_le_of_le_one_right (by positivity) ((div_le_one (one_pos.trans_le h)).mpr (by linarith))

theorem geom_sum (N : ℕ) : ∑ j : Fin (N + 1), (1 / 2 : ℝ) ^ (j:ℕ) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ j) (N + 1)]
  have := Summable.sum_le_tsum (f := fun j : ℕ => (1 / 2 : ℝ) ^ j) (Finset.range (N + 1)) (fun _ _ => by positivity) summable_geometric_two
  rwa [tsum_geometric_two] at this

theorem heft_sum (N : ℕ) : ∑ j : Fin (N + 1), heft r s j ≤ 2 := (Finset.sum_le_sum fun _ _ => heft_le _).trans (geom_sum N)

/-- The tree that carries a given set of marks. -/
def tree (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (ι : Type) [Fintype ι] : Bush (gauss ι) k s :=
  ((exists_trees h0 h1 hm).choose_spec.choose_spec ι).choose

theorem tree_noise (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (ι : Type) [Fintype ι] :
    (tree h0 h1 hm ι).noise = (exists_trees h0 h1 hm).choose := ((exists_trees h0 h1 hm).choose_spec.choose_spec ι).choose_spec.1

variable (r s) in
/-- A sequence of finite systems with a parameter. -/
structure Series (Θ : Type) [MeasurableSpace Θ] where
  h0 : ∀ i, 0 < s i
  h1 : ∀ i, s i < 1
  hm : StrictMono s
  d : ℕ → ℕ
  ι : ℕ → Type
  [fι : ∀ N, Fintype (ι N)]
  Y : ℕ → Type
  [mY : ∀ N, MeasurableSpace (Y N)]
  ν : ∀ N, Measure (Y N)
  [pν : ∀ N, IsProbabilityMeasure (ν N)]
  M : ℕ → ℕ
  M_pos : ∀ N, 0 < M N
  U : ℕ → Type
  [mU : ∀ N, MeasurableSpace (U N)]
  [sU : ∀ N, StandardBorelSpace (U N)]
  ρ : ∀ N, Measure (U N)
  [pρ : ∀ N, IsProbabilityMeasure (ρ N)]
  F : ∀ N, U N → Matrix (Fin (d N)) r ℝ
  F_meas : ∀ N a i, Measurable fun u => F N u a i
  unit : ∀ N u, (F N u)ᵀ * F N u = 1
  core : ∀ N, Θ → Core (ι N) k (Y N) (M N) (U N)
  meas : ∀ N, Measurable fun q : (Θ × ((Fin (M N) → Y N) × Coef (ι N) k)) × U N => (core N q.1.1).B q.1.2.1 q.1.2.2 q.2
  g : ℕ → ℝ
  g_pos : ∀ N, 0 < g N
  b : ℕ → ℝ
  size : ∀ N θ, (core N θ).r * √(M N) + (core N θ).L ≤ b N
  grow : Tendsto g atTop atTop
  small : Tendsto (fun N => b N / g N) atTop (𝓝 0)

attribute [instance] Series.fι Series.mY Series.pν Series.mU Series.sU Series.pρ

namespace Series
variable {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

/-- The marks used at one size. -/
abbrev Marks (N : ℕ) : Type := S.ι N ⊕ Σ j : Fin (N + 1), Slot (S.d N) (names r s j).1

/-- The sizes of the perturbations. -/
def V (N : ℕ) (j : Fin (N + 1)) : ℝ := S.g N * heft r s j

theorem V_pos (N : ℕ) (j : Fin (N + 1)) : 0 < S.V N j := mul_pos (S.g_pos N) (heft_pos _)

theorem V_sum (N : ℕ) : ∑ j, S.V N j ≤ 2 * S.g N := by
  simp only [V, ← Finset.mul_sum]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (heft_sum N) (S.g_pos N).le

/-- The perturbed system. -/
def sys (N : ℕ) (θ : Θ) : Stir (S.Marks N) k (S.Y N) (S.M N) (S.U N) (Fin (N + 1)) :=
  (S.core N θ).stir (S.F_meas N) (S.unit N) S.h0 S.hm (fun j : Fin (N + 1) => (names r s j).1) (S.V N) (S.V_pos N) fun j => (names r s j).2

/-- Its kernels. -/
def fr (N : ℕ) (θ : Θ) : Framed (S.sys N θ) s r (S.d N) :=
  (S.core N θ).framed (S.F_meas N) (S.unit N) S.h0 S.hm (fun j : Fin (N + 1) => (names r s j).1) (S.V N) (S.V_pos N) fun j => (names r s j).2

/-- Its tree. -/
def tr (N : ℕ) : Bush (gauss (S.Marks N)) k s := tree S.h0 S.h1 S.hm _

/-- The Gaussian field of its marks. -/
def field (N : ℕ) : Field (((Fin (S.M N) → S.Y N) × (S.Marks N → ℝ)) × (S.tr N).A) ((S.tr N).J × Coef (S.Marks N) k) :=
  ((S.tr N).exists_whole (Measure.pi fun _ : Fin (S.M N) => S.ν N)).choose

theorem whole (N : ℕ) : Whole (Measure.pi fun _ : Fin (S.M N) => S.ν N) (S.tr N) (S.field N) :=
  ((S.tr N).exists_whole (Measure.pi fun _ : Fin (S.M N) => S.ν N)).choose_spec

/-- The error of one perturbation, relative to its size. -/
def err (e N : ℕ) (w : Θ × (ℕ → ℝ)) : ℝ≥0∞ :=
  if h : e < N + 1 then ENNReal.ofReal (S.g N)⁻¹ * (S.sys N w.1).miss (S.tr N) (S.ρ N) (S.ν N) (S.field N) (fun j => w.2 j) ⟨e, h⟩ else 0
end Series

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- A kernel that vanishes has no defect. -/
theorem Stir.dull {ι : Type} [Fintype ι] {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] [StandardBorelSpace U] {J : Type} [Fintype J]
    {N : ℕ} (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {F : U → Matrix (Fin N) r ℝ} (hF : ∀ a i, Measurable fun u => F u a i) (hU : ∀ u, (F u)ᵀ * F u = 1)
    (x : J → ℝ) {l : List (Name r)} (hl : ¬ 0 < peak s l) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ) :
    defect (S.arr c ρ ν F x) (mono l) i f = 0 := by
  have z (a b : c.J × U) : mono l (cell c F a b) = 0 :=
    abs_nonpos_iff.mp ((mono_le h0 hm (hU _) (hU _) l (Color.Schedule.height c.shape a.1 b.1)).trans (not_lt.mp hl))
  rw [arr, (Classical.choice (S.drawer c ρ ν x)).defect_eq (cell_meas c hF) (mono l).continuous.measurable (C := 0) (fun a b => by rw [z, abs_zero]) i f]
  simp [z, draws]

namespace Series
variable {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

/-- Its overlap array. -/
def law (N : ℕ) (w : Θ × (ℕ → ℝ)) : ProbabilityMeasure (Sheet (Block r)) :=
  ⟨(S.sys N w.1).arr (S.tr N) (S.ρ N) (S.ν N) (S.F N) fun j => w.2 j, ((S.sys N w.1).arr_shape (S.tr N) (S.ρ N) (S.ν N) S.h0 S.h1 S.hm (S.F_meas N) (S.unit N) _).1⟩

theorem law_shape (N : ℕ) (w : Θ × (ℕ → ℝ)) : Shape (S.law N w : Measure (Sheet (Block r))) :=
  ((S.sys N w.1).arr_shape (S.tr N) (S.ρ N) (S.ν N) S.h0 S.h1 S.hm (S.F_meas N) (S.unit N) _).2
end Series
end Projection.Gibbs
#print axioms Projection.Gibbs.Series.err
#print axioms Projection.Gibbs.Stir.dull
