import Bands.HeatShape

/-! Step prices and the recursion of the restricted capacity.

A step price on `[0, T]` is the list of its stages. Each stage has a duration and a value. The
recursion starts from `w(0) (1 - |x|)₊ ^ 2`, evolves by the heat semigroup during a stage and
makes a drop of size `1 / w(t) - 1 / w(t-)` between two stages. -/

noncomputable section
open MeasureTheory Set Filter
namespace Band

/-- The profile `p (r - |x|)₊ ^ 2`. -/
def base (p r x : ℝ) : ℝ := p * (max (r - |x|) 0) ^ 2

/-- Carry a profile through further stages, given the price just before them. -/
def evolve : List (ℝ × ℝ) → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [], _, f => f
  | (t, q) :: L, p, f => evolve L q (heat t (drop (1 / q - 1 / p) f))

/-- The answer `F_w(T, ·)` of the recursion for the price with the given stages. -/
def answer : List (ℝ × ℝ) → ℝ → ℝ
  | [] => 0
  | (t, p) :: L => evolve L p (heat t (base p 1))

/-- The length of the time interval. -/
def span (L : List (ℝ × ℝ)) : ℝ := (L.map fun s => s.1).sum

/-- The integral of the price. -/
def budget (L : List (ℝ × ℝ)) : ℝ := (L.map fun s => s.1 * s.2).sum

/-- A positive nonincreasing step price on `[0, T]` with integral at most one. -/
structure IsPrice (T : ℝ) (L : List (ℝ × ℝ)) : Prop where
  nonempty : L ≠ []
  duration : ∀ s ∈ L, 0 < s.1
  positive : ∀ s ∈ L, 0 < s.2
  decreasing : L.Pairwise fun a b => b.2 ≤ a.2
  span_eq : span L = T
  budget_le : budget L ≤ 1

/-! ### Bookkeeping for lists of stages -/

/-- Valid stages following a time with price `p`. -/
def Steps : ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | p, (t, q) :: L => 0 < t ∧ 0 < q ∧ q ≤ p ∧ Steps q L

/-- The price after the given stages. -/
def last : ℝ → List (ℝ × ℝ) → ℝ
  | p, [] => p
  | _, (_, q) :: L => last q L

@[simp] lemma span_nil : span [] = 0 := rfl
@[simp] lemma span_cons (s : ℝ × ℝ) (L) : span (s :: L) = s.1 + span L := by simp [span]
@[simp] lemma span_append (L M) : span (L ++ M) = span L + span M := by simp [span]
@[simp] lemma budget_nil : budget [] = 0 := rfl
@[simp] lemma budget_cons (s : ℝ × ℝ) (L) : budget (s :: L) = s.1 * s.2 + budget L := by
  simp [budget]
@[simp] lemma budget_append (L M) : budget (L ++ M) = budget L + budget M := by simp [budget]

lemma evolve_append (L M : List (ℝ × ℝ)) (p : ℝ) (f : ℝ → ℝ) :
    evolve (L ++ M) p f = evolve M (last p L) (evolve L p f) := by
  induction L generalizing p f with
  | nil => rfl
  | cons s L ih => exact ih _ _

lemma last_append (L M : List (ℝ × ℝ)) (p : ℝ) : last p (L ++ M) = last (last p L) M := by
  induction L generalizing p with
  | nil => rfl
  | cons s L ih => exact ih _

lemma steps_append {L M : List (ℝ × ℝ)} {p : ℝ} :
    Steps p (L ++ M) ↔ Steps p L ∧ Steps (last p L) M := by
  induction L generalizing p with
  | nil => simp [Steps, last]
  | cons s L ih => simp only [List.cons_append, Steps, last, ih, and_assoc]

lemma Steps.last_pos {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) (hp : 0 < p) : 0 < last p L := by
  induction L generalizing p with
  | nil => exact hp
  | cons s L ih => exact ih h.2.2.2 h.2.1

lemma Steps.last_le {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) : last p L ≤ p := by
  induction L generalizing p with
  | nil => exact le_rfl
  | cons s L ih => exact (ih h.2.2.2).trans h.2.2.1

lemma Steps.weaken {L : List (ℝ × ℝ)} {p q : ℝ} (h : Steps p L) (hq : p ≤ q) : Steps q L := by
  cases L with
  | nil => trivial
  | cons s L => exact ⟨h.1, h.2.1, h.2.2.1.trans hq, h.2.2.2⟩

lemma Steps.mem_le {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) {s : ℝ × ℝ} (hs : s ∈ L) :
    0 < s.1 ∧ 0 < s.2 ∧ s.2 ≤ p := by
  induction L generalizing p with
  | nil => simp at hs
  | cons a L ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact ⟨h.1, h.2.1, h.2.2.1⟩
    · have := ih h.2.2.2 hs
      exact ⟨this.1, this.2.1, this.2.2.trans h.2.2.1⟩

lemma Steps.last_le_mem {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) {s : ℝ × ℝ} (hs : s ∈ L) :
    last p L ≤ s.2 := by
  induction L generalizing p with
  | nil => simp at hs
  | cons a L ih =>
    rcases List.mem_cons.1 hs with rfl | hs
    · exact h.2.2.2.last_le
    · exact ih h.2.2.2 hs

lemma Steps.span_nonneg {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) : 0 ≤ span L := by
  induction L generalizing p with
  | nil => simp
  | cons a L ih => rw [span_cons]; exact add_nonneg h.1.le (ih h.2.2.2)

lemma Steps.span_pos {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) (hL : L ≠ []) : 0 < span L := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a L => rw [span_cons]; exact add_pos_of_pos_of_nonneg h.1 h.2.2.2.span_nonneg

lemma Steps.budget_ge {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) :
    last p L * span L ≤ budget L := by
  induction L generalizing p with
  | nil => simp
  | cons a L ih =>
    have h1 := ih h.2.2.2
    have h2 := mul_le_mul_of_nonneg_left h.2.2.2.last_le h.1.le
    simp only [span_cons, budget_cons, last]
    linarith

lemma Steps.budget_nonneg {L : List (ℝ × ℝ)} {p : ℝ} (h : Steps p L) (hp : 0 < p) :
    0 ≤ budget L :=
  (mul_nonneg (h.last_pos hp).le h.span_nonneg).trans h.budget_ge

lemma steps_iff {L : List (ℝ × ℝ)} {p : ℝ} : Steps p L ↔ (∀ s ∈ L, 0 < s.1) ∧
    (∀ s ∈ L, 0 < s.2) ∧ (∀ s ∈ L, s.2 ≤ p) ∧ L.Pairwise fun a b => b.2 ≤ a.2 := by
  induction L generalizing p with
  | nil => simp [Steps]
  | cons a L ih =>
    simp only [Steps, ih, List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, fun s hs => (h6 s hs).trans h3⟩, h6, h7⟩
    · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, _⟩, h6, h7⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The first stage of a price and the validity of the rest. -/
lemma IsPrice.cases {T : ℝ} {L : List (ℝ × ℝ)} (h : IsPrice T L) :
    ∃ t p M, L = (t, p) :: M ∧ 0 < t ∧ 0 < p ∧ Steps p M ∧ t + span M = T ∧
      t * p + budget M ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  match L, h1 with
  | (t, p) :: M, _ =>
    simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons, span_cons,
      budget_cons] at h2 h3 h4 h5 h6
    exact ⟨t, p, M, rfl, h2.1, h3.1, steps_iff.2 ⟨h2.2, h3.2, h4.1, h4.2⟩, h5, h6⟩

lemma isPrice_cons {T t p : ℝ} {M : List (ℝ × ℝ)} (ht : 0 < t) (hp : 0 < p) (hM : Steps p M)
    (hs : t + span M = T) (hb : t * p + budget M ≤ 1) : IsPrice T ((t, p) :: M) := by
  obtain ⟨h1, h2, h3, h4⟩ := steps_iff.1 hM
  refine ⟨by simp, ?_, ?_, ?_, by simpa using hs, by simpa using hb⟩
  · simpa using ⟨ht, fun a b hab => h1 (a, b) hab⟩
  · simpa using ⟨hp, fun a b hab => h2 (a, b) hab⟩
  · exact List.pairwise_cons.2 ⟨h3, h4⟩

/-! ### The initial profile -/

lemma base_eq_of_le {p r x : ℝ} (h : |x| ≤ r) : base p r x = p * (r - |x|) ^ 2 := by
  rw [base, max_eq_left (by linarith)]

lemma base_eq_zero {p r x : ℝ} (h : r ≤ |x|) : base p r x = 0 := by
  rw [base, max_eq_right (by linarith)]; ring

lemma base_profile {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : Profile (base p r) := by
  have hm : ∀ x, 0 ≤ max (r - |x|) 0 := fun x => le_max_right _ _
  have hmr : ∀ x, max (r - |x|) 0 ≤ r := fun x => max_le (by linarith [abs_nonneg x]) hr
  have hl : ∀ x y, |base p r x - base p r y| ≤ p * (2 * r) * |x - y| := by
    intro x y
    have h1 : |max (r - |x|) 0 - max (r - |y|) 0| ≤ |x - y| := by
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have : r - |x| - (r - |y|) = |y| - |x| := by ring
      rw [this, abs_sub_comm x y]
      exact abs_abs_sub_abs_le _ _
    have h2 : base p r x - base p r y = p * ((max (r - |x|) 0 + max (r - |y|) 0) *
        (max (r - |x|) 0 - max (r - |y|) 0)) := by unfold base; ring
    rw [h2, abs_mul, abs_of_nonneg hp, abs_mul, abs_of_nonneg (add_nonneg (hm x) (hm y)),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp
    exact mul_le_mul (by linarith [hmr x, hmr y]) h1 (abs_nonneg _) (by linarith)
  have hc : Continuous (base p r) := by unfold base; fun_prop
  refine ⟨fun x => mul_nonneg hp (sq_nonneg _), fun x y h => ?_, ⟨_, by positivity, hl⟩, ?_⟩
  · refine mul_le_mul_of_nonneg_left ?_ hp
    exact pow_le_pow_left₀ (hm y) (max_le_max_right _ (by linarith)) 2
  · refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun x hx => ?_
    refine base_eq_zero (not_lt.1 fun h => hx ?_)
    exact ⟨(abs_lt.1 h).1.le, (abs_lt.1 h).2.le⟩

/-- A drop from the terminal price only lowers that price. -/
lemma drop_base {p q r : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    drop (1 / q - 1 / p) (base p r) = base q r := by
  have hp : 0 < p := hq.trans_le hqp
  have hd : 0 ≤ 1 / q - 1 / p := sub_nonneg.2 (one_div_le_one_div_of_le hq hqp)
  have hn : ∀ x, 0 ≤ base p r x := fun x => mul_nonneg hp.le (sq_nonneg _)
  funext x
  set m := max (r - |x|) 0 with hm
  have hm0 : 0 ≤ m := le_max_right _ _
  refine le_antisymm ?_ (le_drop fun z => ?_)
  · -- move away from zero by the right amount
    obtain ⟨σ, hσ, hx⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ x = σ * |x| := by
      rcases le_total 0 x with h | h
      · exact ⟨1, by norm_num, by rw [abs_of_nonneg h]; ring⟩
      · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
    have h1 := drop_le hd hn x (σ * (q * m))
    have h2 : |x + (1 / q - 1 / p) * (σ * (q * m))| = |x| + (1 - q / p) * m := by
      have e : x + (1 / q - 1 / p) * (σ * (q * m)) = σ * (|x| + (1 - q / p) * m) := by
        have h3 : (1 / q - 1 / p) * (σ * (q * m)) = σ * ((1 - q / p) * m) := by field_simp
        rw [h3, mul_add, ← hx]
      have hs : |σ| = 1 := by rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, hσ]; norm_num
      have h3 : 0 ≤ 1 - q / p := sub_nonneg.2 ((div_le_one hp).2 hqp)
      rw [e, abs_mul, hs, one_mul, abs_of_nonneg (add_nonneg (abs_nonneg x) (mul_nonneg h3 hm0))]
    have h3 : base p r (x + (1 / q - 1 / p) * (σ * (q * m))) ≤ p * (q / p * m) ^ 2 := by
      rw [base, h2]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) hp.le
      refine max_le ?_ (mul_nonneg (div_nonneg hq.le hp.le) hm0)
      have : r - |x| ≤ m := le_max_left _ _
      linarith
    refine h1.trans ((add_le_add_left h3 _).trans (le_of_eq ?_))
    rw [base, ← hm, mul_pow σ, hσ]
    field_simp
    ring
  · -- the variational form of the harmonic mean
    set y := max (r - |x + (1 / q - 1 / p) * z|) 0 with hy
    have hy0 : 0 ≤ y := le_max_right _ _
    have h1 : m ≤ y + (1 / q - 1 / p) * |z| := by
      refine max_le ?_ (add_nonneg hy0 (mul_nonneg hd (abs_nonneg z)))
      have h2 : r - |x + (1 / q - 1 / p) * z| ≤ y := le_max_left _ _
      have h3 := abs_add_le x ((1 / q - 1 / p) * z)
      rw [abs_mul, abs_of_nonneg hd] at h3
      linarith
    set k := 1 / q - 1 / p with hk
    have hqk : q * k = 1 - q / p := by rw [hk]; field_simp
    have h4 : q * (y + k * |z|) ^ 2 ≤ p * y ^ 2 + k * |z| ^ 2 := by
      have e : p * y ^ 2 + k * |z| ^ 2 - q * (y + k * |z|) ^ 2 = q * k * (p * y - |z|) ^ 2 / p := by
        have hq1 : q * k * p = p - q := by rw [hqk]; field_simp
        have h5 : p * (p * y ^ 2 + k * |z| ^ 2 - q * (y + k * |z|) ^ 2) =
            q * k * (p * y - |z|) ^ 2 := by
          clear_value k y
          linear_combination (-p * y ^ 2 - k * |z| ^ 2) * hq1
        rw [← h5]; field_simp
      have : 0 ≤ q * k * (p * y - |z|) ^ 2 / p := by positivity
      linarith
    calc base q r x = q * m ^ 2 := rfl
      _ ≤ q * (y + k * |z|) ^ 2 := by gcongr
      _ ≤ p * y ^ 2 + k * |z| ^ 2 := h4
      _ = _ := by rw [sq_abs]; rfl

/-! ### Evolution -/

variable {f g : ℝ → ℝ} {p : ℝ} {L : List (ℝ × ℝ)}

lemma drop_size {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) : 0 ≤ 1 / q - 1 / p :=
  sub_nonneg.2 (one_div_le_one_div_of_le hq hqp)

lemma evolve_profile (h : Steps p L) (hf : Profile f) : Profile (evolve L p f) := by
  induction L generalizing p f with
  | nil => exact hf
  | cons s L ih =>
    exact ih h.2.2.2 ((hf.drop (drop_size h.2.1 h.2.2.1)).heat h.1.le)

/-- One-sided comparisons pass through all operations. -/
theorem evolve_affine {c b : ℝ} (hc : 1 ≤ c) (h : Steps p L) (hf : Profile f) (hg : Profile g)
    (hfg : ∀ x, f x ≤ c * g x + b) (x : ℝ) : evolve L p f x ≤ c * evolve L p g x + b := by
  induction L generalizing p f g with
  | nil => exact hfg x
  | cons s L ih =>
    have hd := drop_size h.2.1 h.2.2.1
    exact ih h.2.2.2 ((hf.drop hd).heat h.1.le) ((hg.drop hd).heat h.1.le)
      (heat_affine (hf.drop hd) (hg.drop hd) (drop_affine hd hc hf.nonneg hfg))

lemma evolve_mono (h : Steps p L) (hf : Profile f) (hg : Profile g) (hfg : ∀ x, f x ≤ g x)
    (x : ℝ) : evolve L p f x ≤ evolve L p g x := by
  simpa using evolve_affine le_rfl h hf hg (c := 1) (b := 0) (by simpa using hfg) x

/-- Drops only decrease the profile. -/
theorem evolve_le_heat (h : Steps p L) (hf : Profile f) (x : ℝ) :
    evolve L p f x ≤ heat (span L) f x := by
  induction L generalizing p f with
  | nil => simp [evolve]
  | cons s L ih =>
    have hd := drop_size h.2.1 h.2.2.1
    refine (ih h.2.2.2 ((hf.drop hd).heat h.1.le)).trans ?_
    rw [heat_heat (hf.drop hd) h.2.2.2.span_nonneg h.1.le, span_cons, add_comm]
    exact heat_mono (hf.drop hd) hf (drop_le_self hd hf.nonneg) x

lemma evolve_mass_le (h : Steps p L) (hf : Profile f) : mass (evolve L p f) ≤ mass f := by
  rw [← heat_mass hf (span L)]
  exact mass_mono (evolve_profile h hf) (hf.heat h.span_nonneg) (evolve_le_heat h hf)

/-- Multiply the price and the profile by the same factor. -/
lemma evolve_smul {c : ℝ} (hc : 0 < c) (L : List (ℝ × ℝ)) (p : ℝ) (f : ℝ → ℝ) :
    evolve (L.map fun s => (s.1, c * s.2)) (c * p) (fun x => c * f x) =
      fun x => c * evolve L p f x := by
  induction L generalizing p f with
  | nil => rfl
  | cons s L ih =>
    simp only [List.map_cons, evolve]
    have e : 1 / (c * s.2) - 1 / (c * p) = (1 / s.2 - 1 / p) / c := by
      rw [sub_div, div_div, div_div, mul_comm s.2, mul_comm p]
    rw [e, drop_smul hc, heat_smul, ih]

end Band
