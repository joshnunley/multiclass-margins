import Pursuit.BranchComp
import Pursuit.Grove
import Pursuit.CascadeValue
/-! A random tree of finite depth with independent marks on its branches. The masses and the marks
are fixed first, and any leaf energy of light growth can then be put on it. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color
variable {X P T : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace T]

/-- The log masses as an infinite list. -/
def extend {k : ℕ} (s : Fin k → ℝ) (i : ℕ) : ℝ := if h : i < k then s ⟨i, h⟩ else 0

theorem extend_cons {k : ℕ} (s : ℝ) (t : Fin k → ℝ) : (fun j => extend (Fin.cons s t : Fin (k + 1) → ℝ) (j + 1)) = extend t := by
  funext j
  by_cases h : j < k
  · rw [extend, dif_pos (Nat.succ_lt_succ h), extend, dif_pos h]; rfl
  · rw [extend, dif_neg (by omega), extend, dif_neg h]

/-- The tree with an energy at its leaves is a family in the sense of the recursion. -/
def Flow (κ : Measure X) {k : ℕ} (s : Fin k → ℝ) {A B J : Type} [MeasurableSpace A] [MeasurableSpace B] (t : ℝ) (μ : Measure A) (ν : Measure B)
    (forget : A → B) (w : J → B → ℝ) (mass : B → ℝ) (dist : J → J → ℕ) (path : J → Fin k → ℕ) (br : J → A → Fin k → X) (f : P × (Fin k → X) → ℝ) : Prop :=
  ∃ d : Family P A B t, (∀ p, d.original p = μ) ∧ d.bare = ν ∧ d.forget = forget ∧ d.mass = mass ∧ d.energy = value κ k s f ∧
    (∀ p, ∀ᵐ a ∂μ, (∑' j, w j (forget a) * Real.exp (f (p, br j a))) = d.weighted p a) ∧
    Agrees (Measure.dirac ()) d w (fun j z => f (z.1.1, br j z.1.2)) dist (fun j z => (z.1.1, br j z.1.2)) ∧
    ((∀ z, f z = 0) → Grown (Measure.dirac ()) 1 d w fun j z => f (z.1.1, br j z.1.2)) ∧ ∀ [IsProbabilityMeasure κ], Twofold κ s d dist br f ∧ Allfold κ s d path br f

/-- The motion of the marks along one branch. -/
structure Grow {A B J : Type} [MeasurableSpace A] [MeasurableSpace J] {k : ℕ} (μ : Measure A) (forget : A → B) (dist : J → J → ℕ)
    (br : J → A → Fin k → X) (φ : Field X T) (ψ : Field A (J × (Fin k → T))) : Prop where
  law : ψ.P = μ
  g : ∀ a u, ψ.g a u = ∑ i, φ.g (br u.1 a i) (u.2 i)
  size : ∀ u, ψ.size u = ∑ i, φ.size (u.2 i)
  fix : ∀ ε u a, forget (ψ.move ε u a) = forget a
  move : ∀ ε u a j i, br j (ψ.move ε u a) i = if (i:ℕ) < dist u.1 j then φ.move ε (u.2 i) (br j a i) else br j a i

/-- A marked random tree with `k` levels. -/
structure Bush (κ : Measure X) (k : ℕ) (s : Fin k → ℝ) where
  A : Type
  B : Type
  J : Type
  [ma : MeasurableSpace A]
  [mb : MeasurableSpace B]
  [mj : MeasurableSpace J]
  [sa : StandardBorelSpace A]
  [sb : StandardBorelSpace B]
  [sj : MeasurableSingletonClass J]
  [cj : Countable J]
  [na : Nonempty A]
  [nb : Nonempty B]
  [nj : Nonempty J]
  t : ℝ
  cap : t ≤ 1
  top : ∀ u, u < 1 → (∀ i, u < s i) → u < t
  μ : Measure A
  ν : Measure B
  [pμ : IsProbabilityMeasure μ]
  [pν : IsProbabilityMeasure ν]
  forget : A → B
  proj : MeasurePreserving forget μ ν
  w : J → B → ℝ
  wm : ∀ j, Measurable (w j)
  w0 : ∀ j b, 0 < w j b
  mass : B → ℝ
  moments : Mass t ν mass
  total : ∀ᵐ b ∂ν, (∑' j, w j b) = mass b
  dist : J → J → ℕ
  path : J → Fin k → ℕ
  br : J → A → Fin k → X
  brm : ∀ j, Measurable (br j)
  share : ∀ i j a (l : Fin k), (l:ℕ) < dist i j → br i a l = br j a l
  shape : Schedule (⟨t, ν, w, mass, dist⟩ : Shape B J) k (extend s)
  run : ∀ {b : X → ℝ}, Light κ b → ∀ {P : Type} [MeasurableSpace P] {a : P → ℝ} {f : P × (Fin k → X) → ℝ}, Tame b a f → Flow κ s t μ ν forget w mass dist path br f
  grow : ∀ {T : Type} [MeasurableSpace T] (φ : Field X T), φ.P = κ → ∃ ψ : Field A (J × (Fin k → T)), Grow μ forget dist br φ ψ

attribute [instance] Bush.ma Bush.mb Bush.mj Bush.sa Bush.sb Bush.sj Bush.cj Bush.na Bush.nb Bush.nj Bush.pμ Bush.pν

variable {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

/-- The tree with one leaf and no marks. -/
def Bush.tip (κ : Measure X) (s : Fin 0 → ℝ) : Bush κ 0 s where
  A := Unit
  B := Unit
  J := Unit
  t := 1
  cap := le_rfl
  top _ h _ := h
  μ := Measure.dirac ()
  ν := Measure.dirac ()
  forget := id
  proj := MeasurePreserving.id _
  w _ _ := 1
  wm _ := measurable_const
  w0 _ _ := one_pos
  mass _ := 1
  moments := Mass.unit _
  total := Eventually.of_forall fun _ => by simp
  dist _ _ := 0
  path _ := Fin.elim0
  br _ _ := Fin.elim0
  brm _ := measurable_const
  share _ _ _ l := l.elim0
  shape := Schedule.tip _
  run {b} _ {P} _ a f hf := by
    have m : Measurable fun p : P => f (p, Fin.elim0) := hf.meas.comp (measurable_id.prodMk measurable_const)
    refine ⟨leaf _ m, fun _ => rfl, rfl, rfl, rfl, rfl, fun p => Eventually.of_forall fun a => ?_, ?_, fun h => ?_, ?_⟩
    · simp [leaf]
    · refine ⟨univ, MeasurableSet.univ, fun _ => Eventually.of_forall fun _ => mem_univ _, fun z _ =>
        ⟨Equiv.refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ?_⟩⟩
      simp [leafValue, leaf]
    · let r : RowScore P Unit 1 := ⟨fun z => f (z.1, Fin.elim0), m.comp measurable_fst, fun z => by rw [h]; simp, zero_le_one⟩
      have g := Grown.tip (ν := Measure.dirac ()) r
      have e : r.root (Measure.dirac ()) = leaf (fun p => f (p, Fin.elim0)) m := by
        have : (fun p => up 1 (Measure.dirac ()) fun v => r.h (p, v)) = fun p => f (p, Fin.elim0) := by
          funext p; simp [up, Z, r]
        unfold RowScore.root
        congr 1
      rw [e] at g
      exact g
    · refine ⟨⟨fun p i => ⟨measurable_id.prodMk measurable_const, ?_⟩, fun p i j => ⟨measurable_id.prodMk measurable_const, ?_⟩⟩, fun p => ⟨measurable_id.prodMk measurable_const, ?_⟩⟩
      · simp [leaf, lane, Measure.map_dirac, Measure.dirac_prod_dirac]
      · simp [leaf, lanes, Measure.map_dirac, Measure.dirac_prod_dirac]
      · rw [grove, Kernel.const_apply, Measure.map_dirac' (pick_meas _)]
        simp only [leaf, Measure.dirac_prod_dirac, Kernel.const_apply]
        rw [Measure.map_dirac' (measurable_id.prodMk measurable_const)]
        rfl
  grow {T} _ φ _ := by
    refine ⟨Field.zero (Measure.dirac ()) _, ⟨rfl, fun _ _ => ?_, fun _ => ?_, fun _ _ _ => rfl, fun _ _ _ _ i => i.elim0⟩⟩
    · simp [Field.zero]
    · simp [Field.zero]

theorem Tame.finite (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {u : ℝ} (hu : 0 < u) {a : P → ℝ}
    {f : (P × X) × (Fin k → X) → ℝ} (hf : Tame b (fun z : P × X => a z.1 + b z.2) f) (p : P) : FiniteStep u κ fun x => value κ k s f (p, x) := by
  obtain ⟨C, hC⟩ := value_ok hb k s hs
  obtain ⟨m, e⟩ := hC hf
  exact (hb.step hu (m.comp measurable_prodMk_left) (a := a p + C) fun x => (e (p, x)).trans (by simp only; linarith)).1

omit [IsProbabilityMeasure κ] in
/-- The transitions after reweighting can be chosen measurably in the common data. -/
theorem posterior {A B : Type} [MeasurableSpace A] [MeasurableSpace B] [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace A] [Nonempty A]
    {t s : ℝ} (d : Family (P × X) A B t) (src : Rank.Source s) (K : Kernel P X) [IsMarkovKernel K]
    (hf : ∀ p, FiniteStep s (K p) fun x => d.energy (p, x)) :
    ∃ last : Kernel P (Cloud (X × A)), IsMarkovKernel last ∧
      ∀ p, Process s (law s (K p) (fun x => d.energy (p, x)) ⊗ₘ atParent d.tilted p) (last p) := by
  let D := fun p x => ENNReal.ofReal (Real.exp (s * (d.energy (p, x) - recursion s K d.energy p)))
  have m : Measurable (Function.uncurry D) := ((d.me.sub ((recursion_meas s K d.me).comp measurable_fst)).const_mul _).exp.ennreal_ofReal
  have e (p) : K.withDensity D p = law s (K p) (fun x => d.energy (p, x)) := Kernel.withDensity_apply K m p
  have : IsMarkovKernel (K.withDensity D) := ⟨fun p => by rw [e]; exact (hf p).probability⟩
  obtain ⟨last, hl, q⟩ := src.clouds (K.withDensity D ⊗ₖ d.tilted)
  refine ⟨last, hl, fun p => ?_⟩
  rw [← e, ← Rank.fiber]
  exact q p

variable [StandardBorelSpace X] [Nonempty X]

/-- One more level at the root. -/
def Bush.node {k : ℕ} {s : Fin k → ℝ} (c : Bush κ k s) {u : ℝ} (hu : 0 < u) (hs : ∀ i, 0 < s i) (hc : u < c.t) :
    Bush κ (k + 1) (Fin.cons u s) where
  A := Cloud (X × c.A)
  B := Cloud c.B
  J := ℕ × c.J
  t := u
  cap := (hc.trans_le c.cap).le
  top _ _ h := by simpa using h 0
  μ := Renewal.cloudLaw u (κ.prod c.μ)
  ν := Renewal.cloudLaw u c.ν
  forget := remap fun z => c.forget z.2
  proj := tree_projection hu (Renewal.process hu _) (Renewal.process hu _) (c.proj.comp measurePreserving_snd)
  w := paths c.w
  wm i := (measurable_pi_apply i.1).snd.exp.mul ((c.wm i.2).comp (measurable_pi_apply i.1).fst)
  w0 _ _ := mul_pos (Real.exp_pos _) (c.w0 _ _)
  mass x := Cascade.total x c.mass
  moments := c.moments.parent hu hc c.cap (Renewal.process hu _)
  total := by
    have hp := Renewal.process hu c.ν
    have a := all_marks hu hp.ppp (measurableSet_eq_fun (Measurable.tsum c.wm) c.moments.meas) c.total
    have e := all_marks hu hp.ppp (measurableSet_lt measurable_const c.moments.meas) c.moments.pos
    filter_upwards [(c.moments.parent hu hc c.cap hp).pos, a, e] with y hy ha hb
    refine flatten (a := fun i => Real.exp (y i).2 * c.mass (y i).1) (fun i => mul_nonneg (Real.exp_pos _).le (c.w0 _ _).le)
      (fun i => mul_pos (Real.exp_pos _) (hb i)) hy (fun i => ?_) rfl
    rw [← show (∑' j, c.w j (y i).1) = c.mass (y i).1 from ha i, ← tsum_mul_left]
    rfl
  dist := depth c.dist
  path := climb c.path
  br i a := Fin.cons (a i.1).1.1 (c.br i.2 (a i.1).1.2)
  brm i := cons_meas.comp ((measurable_pi_apply i.1).fst.fst.prodMk ((c.brm i.2).comp (measurable_pi_apply i.1).fst.snd))
  share i j a l h := by
    have e : i.1 = j.1 := by
      by_contra n
      simp [depth, n] at h
    rw [depth, if_pos e] at h
    refine Fin.cases (fun _ => ?_) (fun l h => ?_) l h
    · simp [e]
    · simp only [Fin.cons_succ, Fin.val_succ] at h ⊢
      rw [e]; exact c.share _ _ _ l (Nat.lt_of_succ_lt_succ h)
  shape := by
    refine Schedule.branch (a := ⟨c.t, c.ν, c.w, c.mass, c.dist⟩)
      ⟨u, hu, hc, (Rank.source hu).some, Renewal.cloudLaw u c.ν, Renewal.process hu _⟩ ?_ ?_
    · simp [extend]
    · rw [extend_cons]; exact c.shape
  run {b} hb {P} _ a f hf := by
    obtain ⟨d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := c.run hb hf.shift
    have fin (p : P) : FiniteStep u κ fun x => d.energy (p, x) := by rw [h5]; exact hf.shift.finite hb hs hu p
    obtain ⟨last, hl, q⟩ := posterior d (Rank.source hu).some (Kernel.const P κ) fin
    have pr (p : P) : κ ⊗ₘ atParent d.original p = κ.prod c.μ := by
      rw [show atParent d.original p = Kernel.const X c.μ from Kernel.ext fun x => h1 (p, x), Measure.compProd_const]
    let L : Level d u :=
      { pos := hu
        lt := hc
        mark := Kernel.const P κ
        fin := fin
        first := Kernel.const P (Renewal.cloudLaw u (κ.prod c.μ))
        last := last
        weights := Renewal.cloudLaw u c.ν
        prior := fun p => by rw [Kernel.const_apply, Kernel.const_apply, pr]; exact Renewal.process hu _
        post := q
        unmarked := by rw [h2]; exact Renewal.process hu _ }
    let D : Sorter (X × c.A) := Classical.choice sorter_exists
    have h3' : (build L D).forget = remap fun z : X × c.A => c.forget z.2 := by change collapse d = _; funext x; rw [collapse, h3]
    refine ⟨build L D, fun p => rfl, rfl, h3', ?_, ?_, fun p => ?_, ?_, fun h => Grown.node (h8 fun z => h _) L D,
      Twofold.node hb (s := Fin.cons u s) (Fin.cases hu hs) hf c.brm h9.1 L D (Rank.source hu).some (fun _ => rfl) h5,
      Allfold.node hb (s := Fin.cons u s) (Fin.cases hu hs) hf c.brm h9.2 L D (Rank.source hu).some (fun _ => rfl) h5⟩
    · change (fun x => Cascade.total x d.mass) = _; rw [h4]
    · change recursion u (Kernel.const P κ) d.energy = _
      rw [h5]; rfl
    · have m : Measurable (below d.weighted p) := d.mw.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have q : Measurable fun y : X × c.A => ∑' i, c.w i (c.forget y.2) * Real.exp (shift f ((p, y.1), c.br i y.2)) :=
        Measurable.tsum fun i => ((c.wm i).comp (c.proj.measurable.comp measurable_snd)).mul
          (hf.shift.meas.comp ((measurable_const.prodMk measurable_fst).prodMk ((c.brm i).comp measurable_snd))).exp
      have hp := Renewal.process hu (κ.prod c.μ)
      have a := all_marks hu hp.ppp (measurableSet_eq_fun q m) ((Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun q m)).mpr
        (Eventually.of_forall fun x => h6 (p, x)))
      have e := all_marks hu hp.ppp (measurableSet_lt measurable_const m) ((Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const m)).mpr
        (Eventually.of_forall fun x => by have := d.positive (p, x); rwa [h1] at this))
      filter_upwards [(build L D).positive p, a, e] with y hy ha hb
      refine flatten (a := fun i => Real.exp (y i).2 * below d.weighted p (y i).1) (fun i => mul_nonneg (mul_nonneg (Real.exp_pos _).le (c.w0 _ _).le) (Real.exp_pos _).le)
        (fun i => mul_pos (Real.exp_pos _) (hb i)) hy (fun i => ?_) rfl
      rw [← show (∑' j, c.w j (c.forget (y i).1.2) * Real.exp (shift f ((p, (y i).1.1), c.br j (y i).1.2))) = below d.weighted p (y i).1 from ha i, ← tsum_mul_left]
      exact tsum_congr fun j => mul_assoc _ _ _
    · obtain ⟨E, e1, e2, e3⟩ := h7.node L D
      refine ⟨E, e1, e2, fun z hz => ?_⟩
      obtain ⟨π, g⟩ := e3 z hz
      refine ⟨π, g.level, fun i v => ?_, g.score, g.weight⟩
      have := congrArg (fun y : (P × X) × (Fin k → X) => ((y.1.1, Fin.cons y.1.2 y.2) : P × (Fin (k + 1) → X))) (g.read i v)
      exact this
  grow {T} _ φ hφ := by
    obtain ⟨ψ, h⟩ := c.grow φ hφ
    let src : Rank.Source u := (Rank.source hu).some
    let τ : (ℕ × c.J) × (Fin (k + 1) → T) → ℕ × (T × (c.J × (Fin k → T))) := fun t => (t.1.1, (t.2 0, (t.1.2, Fin.tail t.2)))
    have hτ : Measurable τ := measurable_fst.fst.prodMk (((measurable_pi_apply 0).comp measurable_snd).prodMk
      (measurable_fst.snd.prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i.succ).comp measurable_snd)))
    refine ⟨((φ.prod ψ).cloud src).pull hτ, ⟨?_, fun a t => ?_, fun t => ?_, fun ε t a => ?_, fun ε t a j i => ?_⟩⟩
    · change ((φ.prod ψ).cloud src).P = _
      rw [Field.cloud_law src hu]
      change Renewal.cloudLaw u (φ.P.prod ψ.P) = _
      simp_rw [hφ, h.law]
    · change ((φ.prod ψ).cloud src).g a (τ t) = _
      rw [Field.cloud_g]
      change φ.g _ _ + ψ.g _ _ = _
      rw [h.g, Fin.sum_univ_succ]; rfl
    · change ((φ.prod ψ).cloud src).size (τ t) = _
      rw [Field.cloud_size]
      change φ.size _ + ψ.size _ = _
      rw [h.size, Fin.sum_univ_succ]; rfl
    · funext n
      change (c.forget (((φ.prod ψ).cloud src).move ε (τ t) a n).1.2, (((φ.prod ψ).cloud src).move ε (τ t) a n).2) = _
      rw [Field.cloud_move]
      by_cases hn : n = t.1.1
      · simp only [τ, if_pos hn]
        exact Prod.ext (h.fix _ _ _) rfl
      · simp only [τ, if_neg hn]; rfl
    · change (Fin.cons (((φ.prod ψ).cloud src).move ε (τ t) a j.1).1.1 (c.br j.2 (((φ.prod ψ).cloud src).move ε (τ t) a j.1).1.2) : Fin (k + 1) → X) i = _
      rw [Field.cloud_move]
      by_cases hn : j.1 = t.1.1
      · simp only [τ, if_pos hn, depth, if_pos hn.symm]
        refine Fin.cases ?_ (fun i => ?_) i
        · simp only [Fin.cons_zero, Fin.val_zero, Nat.zero_lt_succ, if_true]; rfl
        · simp only [Fin.cons_succ, Fin.val_succ, Nat.succ_lt_succ_iff]
          exact h.move _ _ _ _ _
      · simp only [τ, if_neg hn, depth, if_neg (Ne.symm hn), Nat.not_lt_zero, if_false]

/-- **The marked tree exists** for every increasing list of log masses between zero and one. -/
theorem Bush.exists_bush (κ : Measure X) [IsProbabilityMeasure κ] (k : ℕ) (s : Fin k → ℝ) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) : Nonempty (Bush κ k s) := by
  induction k with
  | zero => exact ⟨Bush.tip κ s⟩
  | succ k ih =>
    obtain ⟨c⟩ := ih (Fin.tail s) (fun i => h0 _) (fun i => h1 _) fun i j h => hm (Fin.succ_lt_succ_iff.mpr h)
    have := c.node (h0 0) (fun i => h0 _) (c.top _ (h1 0) fun i => hm (Fin.succ_pos i))
    rw [Fin.cons_self_tail] at this
    exact ⟨this⟩
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.exists_bush
