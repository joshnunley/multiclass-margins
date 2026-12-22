import Pursuit.SignSeeds
/-! A countable ultrametric leaf set with a measurable sampling map.
The law of the masses need not be specified at this step. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Projection.Clock.Sign

structure Tree (c : ℝ) where
  B : Type
  J : Type
  [b : MeasurableSpace B]
  [j : MeasurableSpace J]
  [sc : MeasurableSingletonClass J]
  [ct : Countable J]
  μ : Measure B
  [prob : IsProbabilityMeasure μ]
  pick : B × I → J
  pm : Measurable pick
  d : J → J → ℝ
  diag : ∀ i, d i i = c
  symm : ∀ i j, d i j = d j i
  ultr : ∀ i j k, min (d i j) (d i k) ≤ d j k

attribute [instance] Tree.b Tree.j Tree.sc Tree.ct Tree.prob

variable {c x : ℝ} (a : Tree c) {n : ℕ}

def Tree.matrix (z : a.B × (Fin n → I)) : Square n := fun ij =>
  a.d (a.pick (z.1,z.2 ij.1)) (a.pick (z.1,z.2 ij.2))

def Tree.array (w : a.B × Seeds) : Table := fun i j =>
  a.d (a.pick (w.1,w.2 i)) (a.pick (w.1,w.2 j))

theorem Tree.meas : Measurable (a.matrix (n:=n)) := by
  have h := measurable_of_countable (Function.uncurry a.d)
  exact measurable_pi_lambda _ fun z => h.comp
    ((a.pm.comp (measurable_fst.prodMk ((measurable_pi_apply z.1).comp measurable_snd))).prodMk
      (a.pm.comp (measurable_fst.prodMk ((measurable_pi_apply z.2).comp measurable_snd))))

theorem Tree.panels_meas (n : ℕ) : Measurable (panels a.array n) :=
  a.meas.comp (bare a.μ n).measurable

theorem Tree.similarity (w : a.B × Seeds) : Similarity (a.array w) c :=
  ⟨fun _ => a.diag _,fun _ _ => a.symm _ _,fun _ _ _ => a.ultr _ _ _⟩

structure Level (a : Tree c) (x : ℝ) where
  address : a.J → ℕ
  exactLevel : ∀ i j, address i = address j ↔ x ≤ a.d i j

variable {a} (l : Level a x)

def Level.nodes : Nodes (samples a.μ) a.array x where
  node i w := l.address (a.pick (w.1,w.2 i))
  meas i := (measurable_of_countable _).comp (a.pm.comp (measurable_fst.prodMk
    ((measurable_pi_apply i).comp measurable_snd)))
  link _ _ _ := Eventually.of_forall fun _ => l.exactLevel _ _

def Level.color (b : a.B × Coins) (v : I) := spin (b.2 (l.address (a.pick (b.1,v))))
def Level.center (b : a.B × Coins) := ∫ v, l.color b v

theorem Level.meas : Measurable (Function.uncurry l.color) :=
  (lookup ((measurable_of_countable l.address).comp a.pm)).comp
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd)

theorem Level.center_meas : Measurable l.center :=
  l.meas.stronglyMeasurable.integral_prod_right'.measurable

theorem Level.center_bd (b : a.B × Coins) : |l.center b| ≤ 1 := by
  unfold center
  refine abs_integral_le_integral_abs.trans ?_
  simp [color]

abbrev Trials (a : Tree c) (n : ℕ) := (a.B × Coins) × (Fin n → I)
def old (z : Trials a n) := (z.1.1,z.2)
def Level.obs (i : Fin n) (A : Set (Square n)) (z : Trials a n) :=
  A.indicator 1 (a.matrix (old (a:=a) z)) * l.color z.1 (z.2 i)

theorem Level.obs_meas (i : Fin n) {A : Set (Square n)} (hA : MeasurableSet A) :
    Measurable (l.obs i A) :=
  ((measurable_one.indicator hA).comp (a.meas.comp (measurable_fst.fst.prodMk measurable_snd))).mul
    (l.meas.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))

theorem Level.obs_bd (i : Fin n) (A : Set (Square n)) (z : Trials a n) :
    |l.obs i A z| ≤ 1 := by
  by_cases h : a.matrix (old (a:=a) z) ∈ A <;> simp [obs,h,color]

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Tree.similarity
#print axioms Projection.Clock.Sign.Level.nodes
#print axioms Projection.Clock.Sign.Level.center_bd
