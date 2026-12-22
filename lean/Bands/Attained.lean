import Bands.Coarse
import Bands.Necessity

/-! The price formula. When `u²` is at least the height of the recursion, the region contains a law
that avoids the band. It is a weak limit of the output laws on finer and finer grids. On every fixed
coarse grid the limit has blocks of increments that are independent of the past, so its output is
close to that of a delayed displacement. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal
namespace Band
open Access (Input inputs before Schedule Rows probe W2 region outputs outputLaw)

/-- The output on the fine grid. -/
def outcome {n : ℕ} (u : ℝ) (D : Input 1 (n + 1 + 1) → Fin 1 → ℝ) (p : Input 1 (n + 1 + 1)) :
    Fin 1 → ℝ := fun _ => walk (n + 1) p + u * D p 0

lemma dot0 (v : Fin 1 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

section one
variable {n m q : ℕ} {u a e : ℝ} {D : Input 1 (n + 1 + 1) → Fin 1 → ℝ}

lemma GridDisp.last (hD : GridDisp n u a e D) :
    pred (n + 1 + 1) (even n) D (n + 1) = fun p => D p 0 :=
  condExp_of_stronglyMeasurable (Access.before_le 1 _ _)
    ((measurable_pi_apply 0).comp hD.meas).stronglyMeasurable
    ((coord_memLp hD.sq).integrable (by norm_num))

lemma outcome_meas (hD : GridDisp n u a e D) : Measurable (outcome u D) := by
  refine measurable_pi_iff.2 fun _ => ?_
  exact (walk_before.mono (Access.before_le 1 _ _) le_rfl).add
    (((measurable_pi_apply 0).comp (hD.meas.mono (Access.before_le 1 _ _) le_rfl)).const_mul u)

lemma outcome_coarse (hD : GridDisp n u a e D) (hq : q * m = n + 1) (p : Input 1 (n + 1 + 1)) :
    Access.out u (coarse (even n) D m q p) = outcome u D p := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [Access.out, Pi.add_apply, Pi.smul_apply, coarse_incr, coarse_disp, hq, hD.last]
  rfl

/-- Facts about one fine grid seen on the coarse grid. -/
structure Seen (m : ℕ) (u e : ℝ) (ν : Measure (Fin 1 → ℝ)) (κ : Measure (Rows 1 (m + 1 + 1))) :
    Prop where
  test : ∀ (j : Fin (m + 1 + 1)) (s t : Fin (m + 1 + 1) → Fin 1 → ℝ) (v : Fin 1 → ℝ) (θ : ℝ),
    ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v)) ∂κ =
      Real.exp (-(v ⬝ᵥ (even m (j + 1) - even m j) *ᵥ v) / 2) *
        ∫ x, Real.cos (θ + probe j s t x) ∂κ
  law : κ.map (Access.out u) = ν
  incr : ∀ v : Fin 1 → ℝ, ∫ x, (v ⬝ᵥ Access.incr x) ^ 2 ∂κ = v ⬝ᵥ v
  disp : ∀ v : Fin 1 → ℝ, ∫ x, (v ⬝ᵥ Access.disp x) ^ 2 ∂κ ≤ (1 + e) * (v ⬝ᵥ v)
  later : ∀ i < m + 1, ∀ v : Fin 1 → ℝ,
    ∫ x, (v ⬝ᵥ ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂κ ≤
      (1 - (i : ℝ) / ((m : ℝ) + 1) + e) * (v ⬝ᵥ v)

lemma vec_sq (v x : Fin 1 → ℝ) : (v ⬝ᵥ x) ^ 2 = v ⬝ᵥ v * x 0 ^ 2 := by
  simp [dotProduct]; ring

lemma even_last_step (m : ℕ) : even m (m + 1 + 1) = even m (m + 1) := by
  have hN : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [even]
  rw [if_neg (by omega), if_pos le_rfl]
  push_cast
  rw [div_self hN.ne']

lemma seen_coarse (hD : GridDisp n u a e D) (hq : q * (m + 1) = n + 1) :
    Seen m u e ((inputs (n + 1 + 1) (even n)).map (outcome u D))
      ((inputs (n + 1 + 1) (even n)).map (coarse (even n) D (m + 1) q)) := by
  have hS := even_schedule n
  have hm := coarse_meas (S := even n) (D := D) (m := m + 1) (q := q)
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hqR : (q : ℝ) * ((m : ℝ) + 1) = (n : ℝ) + 1 := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by
    rcases (Nat.cast_nonneg (α := ℝ) q).eq_or_lt with h | h
    · rw [← h, zero_mul] at hqR; linarith
    · exact h
  have hle : ∀ l ≤ m + 1, q * l ≤ n + 1 := fun l hl => by
    rw [← hq]; exact Nat.mul_le_mul_left q hl
  have hgrid : ∀ l ≤ m + 1, even n (q * l) 0 0 = even m l 0 0 := fun l hl => by
    rw [even_apply n (hle l hl), even_apply m hl, ← hqR]
    push_cast; field_simp
  have cont : ∀ {F : Rows 1 (m + 1 + 1) → Fin 1 → ℝ}, Continuous F → ∀ v : Fin 1 → ℝ,
      Continuous fun x => (v ⬝ᵥ F x) ^ 2 := fun hF v => by unfold dotProduct; fun_prop
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j s t v θ
    refine coarse_test (A := even m) hS (by rw [hq]; omega) (fun l hl => ?_) (even_last_step m)
      j s t v θ
    rw [hgrid _ (by omega), hgrid _ (by omega)]
  · rw [Measure.map_map (Access.measurable_out u) hm]
    congr 1
    funext p; exact outcome_coarse hD hq p
  · intro v
    rw [integral_map hm.aemeasurable (cont (by unfold Access.incr; fun_prop) v).aestronglyMeasurable]
    simp_rw [vec_sq, coarse_incr]
    rw [integral_const_mul]
    have h1 : ∫ p, walk (q * (m + 1)) p ^ 2 ∂(inputs (n + 1 + 1) (even n)) = 1 := by
      have h2 := incr_sq hS (j := 0) (k := n + 1) (by omega)
      rw [Finset.sum_Ico_sub (fun l => even n l 0 0) (Nat.zero_le _), even_apply n le_rfl,
        even_apply n (Nat.zero_le _)] at h2
      push_cast at h2
      rw [div_self hN.ne', zero_div, sub_zero] at h2
      rw [hq, ← h2]
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [walk, incr, Finset.range_eq_Ico]
    rw [h1, mul_one]
  · intro v
    rw [integral_map hm.aemeasurable (cont (by unfold Access.disp; fun_prop) v).aestronglyMeasurable]
    simp_rw [vec_sq, coarse_disp, hq, hD.last]
    rw [integral_const_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hD.total (dot0 v)
  · intro i hi v
    have hc : Continuous fun x : Rows 1 (m + 1 + 1) =>
        ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0 := by
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    rw [integral_map hm.aemeasurable (cont hc v).aestronglyMeasurable]
    simp_rw [vec_sq, coarse_later (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hi)), hq, hD.last]
    rw [integral_const_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (dot0 v)
    have h1 : q * i ≤ n := by
      have : q * i < q * (m + 1) := Nat.mul_lt_mul_of_pos_left hi (by exact_mod_cast hq0)
      omega
    refine (hD.delay (q * i) h1).trans (le_of_eq ?_)
    rw [← hqR]; push_cast; field_simp

end one

/-- A weak limit of rows seen on a coarse grid has an output close to the region. -/
lemma limit_near {m : ℕ} {u e : ℝ} (he : 0 < e) {α : Type*} (l : Ultrafilter α)
    {κ : α → ProbabilityMeasure (Rows 1 (m + 1 + 1))} {ρ : ProbabilityMeasure (Rows 1 (m + 1 + 1))}
    (hρ : Tendsto κ l (𝓝 ρ)) {R : ℝ}
    (hi : ∀ k, Integrable (fun x : Rows 1 (m + 1 + 1) => ‖x‖ ^ 2) (κ k : Measure _))
    (hR : ∀ k, ∫ x, ‖x‖ ^ 2 ∂(κ k : Measure (Rows 1 (m + 1 + 1))) ≤ R)
    {ν : α → Measure (Fin 1 → ℝ)} {ε : α → ℝ} (hε : Tendsto ε l (𝓝 0))
    (hs : ∀ᶠ k in l, Seen m u (ε k) (ν k) (κ k)) (hme : 2 / ((m : ℝ) + 1) ≤ e) (he1 : e < 1) :
    ∃ ν' ∈ outputs 1 u, W2 ((ρ : Measure (Rows 1 (m + 1 + 1))).map (Access.out u)) ν' ≤
      ENNReal.ofReal (2 * √(e * (6 + 8 * u ^ 2))) := by
  have hS := even_schedule m
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hρ2 : MemLp (fun x => x) 2 (ρ : Measure (Rows 1 (m + 1 + 1))) := by
    have h := (Access.weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) hi
      (Eventually.of_forall hR)).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hκ2 : ∀ k, MemLp (fun x => x) 2 (κ k : Measure (Rows 1 (m + 1 + 1))) := fun k =>
    (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 (hi k)
  have hcos : ∀ {f : Rows 1 (m + 1 + 1) → ℝ}, Continuous f →
      Tendsto (fun k => ∫ x, Real.cos (f x) ∂(κ k : Measure (Rows 1 (m + 1 + 1)))) l
        (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure (Rows 1 (m + 1 + 1))))) := by
    intro f hf
    let F : BoundedContinuousFunction (Rows 1 (m + 1 + 1)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.cos (f x))
        (Real.continuous_cos.comp hf) 1 fun x => by simpa using Real.abs_cos_le_one _
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F
  -- second moments in the limit
  have hsq : ∀ (F : Rows 1 (m + 1 + 1) → Fin 1 → ℝ), Continuous F →
      (∀ k, MemLp F 2 (κ k : Measure (Rows 1 (m + 1 + 1)))) → ∀ (v : Fin 1 → ℝ) (A : ℝ),
      (∀ᶠ k in l, ∫ x, (v ⬝ᵥ F x) ^ 2 ∂(κ k : Measure (Rows 1 (m + 1 + 1))) ≤ A) →
      ∫ x, (v ⬝ᵥ F x) ^ 2 ∂(ρ : Measure (Rows 1 (m + 1 + 1))) ≤ A := by
    intro F hF hF2 v A hA
    refine (Access.weak_le hρ (F := fun x => (v ⬝ᵥ F x) ^ 2) (by unfold dotProduct; fun_prop)
      (fun x => sq_nonneg _) (fun k => ?_) hA).2
    have h2 : MemLp (fun x => v ⬝ᵥ F x) 2 (κ k : Measure (Rows 1 (m + 1 + 1))) := by
      unfold dotProduct
      exact memLp_finsetSum _ fun i _ => ((memLp_pi_iff.1 (hF2 k)) i).const_mul (v i)
    exact h2.integrable_sq
  have hsmall : ∀ᶠ k in l, ε k ≤ e / 2 := hε.eventually (ge_mem_nhds (by linarith))
  have hv0 : ∀ v : Fin 1 → ℝ, 0 ≤ v ⬝ᵥ v := dot0
  have hone : ∀ v : Fin 1 → ℝ, v ⬝ᵥ (1 - (0 : ℝ) • even m 1) *ᵥ v = v ⬝ᵥ v := fun v => by simp
  have hstep : ∀ i < m + 1, ∀ v : Fin 1 → ℝ, v ⬝ᵥ (1 - even m (i + 1)) *ᵥ v =
      (1 - ((i : ℝ) + 1) / ((m : ℝ) + 1)) * (v ⬝ᵥ v) := fun i hi v => by
    have h3 := even_apply m (j := i + 1) (by omega)
    simp only [dotProduct, Matrix.mulVec, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Matrix.sub_apply, Matrix.one_apply_eq, h3]
    push_cast; ring
  have mem1 : ∀ k, MemLp (fun x : Rows 1 (m + 1 + 1) => Access.incr x) 2
      (κ k : Measure (Rows 1 (m + 1 + 1))) := fun k => by
    unfold Access.incr
    exact memLp_finsetSum _ fun j _ => (memLp_pi_iff.1 (memLp_prod_iff.1 (hκ2 k)).1) j
  have memk : ∀ k (j : Fin (m + 1 + 1)), MemLp (fun x : Rows 1 (m + 1 + 1) => x.2 j) 2
      (κ k : Measure (Rows 1 (m + 1 + 1))) := fun k j =>
    (memLp_pi_iff.1 (memLp_prod_iff.1 (hκ2 k)).2) j
  -- the limit is an exact row law on the coarse grid
  have hloose := Access.limit_loose hS u le_rfl he l
    (fun _ => (ρ : Measure (Rows 1 (m + 1 + 1)))) (M := ∫ x : Rows 1 (m + 1 + 1), ‖x‖ ^ 2 ∂(ρ : Measure (Rows 1 (m + 1 + 1))))
    (fun _ => hρ2) (fun _ => le_rfl) (fun j s t v θ _ => by
      have h1 : Continuous fun x : Rows 1 (m + 1 + 1) => θ + (probe j s t x + x.1 j ⬝ᵥ v) := by
        unfold dotProduct; fun_prop
      have h2 : Continuous fun x : Rows 1 (m + 1 + 1) => θ + probe j s t x := by fun_prop
      have h3 := (hcos h1).sub ((hcos h2).const_mul
        (Real.exp (-(v ⬝ᵥ (even m (j + 1) - even m j) *ᵥ v) / 2)))
      have h4 : (fun k => ∫ x, Real.cos (θ + (probe j s t x + x.1 j ⬝ᵥ v))
          ∂(κ k : Measure (Rows 1 (m + 1 + 1))) -
          Real.exp (-(v ⬝ᵥ (even m (j + 1) - even m j) *ᵥ v) / 2) *
            ∫ x, Real.cos (θ + probe j s t x) ∂(κ k : Measure (Rows 1 (m + 1 + 1)))) =ᶠ[l]
          fun _ => 0 := hs.mono fun k hk => by
        simp only; rw [hk.test j s t v θ, sub_self]
      have h5 := tendsto_nhds_unique h3 (tendsto_const_nhds.congr' h4.symm)
      rw [h5]; exact tendsto_const_nhds)
    (fun η hη => Eventually.of_forall fun _ v => by
      refine hsq _ (by unfold Access.incr; fun_prop) mem1 v _ (hs.mono fun k hk => ?_)
      rw [hk.incr v]
      exact le_mul_of_one_le_left (hv0 v) (by linarith))
    (Eventually.of_forall fun _ v => by
      refine hsq _ (by unfold Access.disp; fun_prop) (fun k => ?_) v _
        ((hs.and hsmall).mono fun k hk => ?_)
      · unfold Access.disp; exact memLp_finsetSum _ fun j _ => memk k j
      · refine (hk.1.disp v).trans ?_
        rw [hone]
        nlinarith [hv0 v, hk.2])
    (fun i hi => Eventually.of_forall fun _ v => by
      have hc : Continuous fun x : Rows 1 (m + 1 + 1) =>
          ∑ j : Fin (m + 1 + 1), if i < j.1 then x.2 j else 0 := by
        refine continuous_finsetSum _ fun j _ => ?_
        split_ifs <;> fun_prop
      refine hsq _ hc (fun k => ?_) v _ ((hs.and hsmall).mono fun k hk => ?_)
      · refine memLp_finsetSum _ fun j _ => ?_
        split_ifs
        · exact memk k j
        · exact MemLp.zero
      · refine (hk.1.later i hi v).trans ?_
        rw [hstep i hi]
        have h1 : ((i : ℝ) + 1) / ((m : ℝ) + 1) = (i : ℝ) / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) :=
          add_div _ _ _
        have h2 : 1 / ((m : ℝ) + 1) ≤ e / 2 := by
          have : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
          linarith
        rw [h1, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by linarith [hk.2]) (hv0 v))
    (δ := √(e * (6 + 8 * u ^ 2))) (Real.sqrt_pos.2 (by positivity))
  obtain ⟨-, D, hD, h1⟩ := hloose.exists
  obtain ⟨S', D', t1, t2, t3⟩ := Access.tighten (u := u) hS le_rfl (fun h => absurd h (by omega))
    he he1 he.le le_rfl hD
  have hDm : Measurable D := hD.meas.mono (Access.before_le 1 _ _) le_rfl
  have hout : Measurable fun p : Input 1 (m + 1 + 1) => ∑ j, p.2 j + u • D p := by fun_prop
  have : IsProbabilityMeasure (outputLaw (m + 1 + 1) (even m) u D) :=
    Measure.isProbabilityMeasure_map hout.aemeasurable
  refine ⟨outputLaw (m + 1 + 1) S' u D', ⟨_, S', D', t1, by simpa using t2, rfl⟩, ?_⟩
  refine (Access.W2_triangle _ (outputLaw (m + 1 + 1) (even m) u D) _).trans ?_
  rw [two_mul, ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
  exact add_le_add h1 (t3.trans (ENNReal.ofReal_le_ofReal (by simp)))

/-- **One law for all prices.** With `θ = 0` this is attainment in the price formula at `u² = s²`,
and `θ > 0` gives a law that avoids a larger band when `u` is larger than needed. -/
theorem attained {a u θ s : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hθ0 : 0 ≤ θ) (hs0 : 0 < s)
    (hbs : least a ≤ s ^ 2) (hθu : θ + (1 + θ) * s = u) :
    ∃ ν ∈ region 1 u, ∀ᵐ x ∂ν, (1 + θ) * a ≤ |x 0| := by
  have hpow : ∀ k : ℕ, 2 ^ k - 1 + 1 = 2 ^ k := fun k => Nat.sub_add_cancel Nat.one_le_two_pow
  have hpowR : ∀ k : ℕ, ((2 ^ k - 1 : ℕ) : ℝ) + 1 = 2 ^ k := fun k => by exact_mod_cast hpow k
  set ε : ℕ → ℝ := fun k => (1 / 2 : ℝ) ^ k with hε
  have hε0 : ∀ k, 0 < ε k := fun k => by positivity
  have hε1 : ∀ k, ε k ≤ 1 := fun k => pow_le_one₀ (by norm_num) (by norm_num)
  choose D hD using fun k => grid_disp ha hu0 hθ0 hs0 hbs hθu (2 ^ k - 1) (hε0 k)
  let ν : ℕ → ProbabilityMeasure (Fin 1 → ℝ) := fun k =>
    ⟨(inputs (2 ^ k - 1 + 1 + 1) (even (2 ^ k - 1))).map (outcome u (D k)),
      Measure.isProbabilityMeasure_map (outcome_meas (hD k)).aemeasurable⟩
  have hD2 : ∀ k, ∫ p, D k p 0 ^ 2 ∂(inputs (2 ^ k - 1 + 1 + 1) (even (2 ^ k - 1))) ≤ 2 :=
    fun k => (hD k).total.trans (by linarith [hε1 k])
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hεl : Tendsto ε l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mono_left hl
  -- coarse views
  have hview : ∀ i k : ℕ, ∃ κ : ProbabilityMeasure (Rows 1 (2 ^ i - 1 + 1 + 1)),
      Integrable (fun x : Rows 1 (2 ^ i - 1 + 1 + 1) => ‖x‖ ^ 2) (κ : Measure _) ∧
      ∫ x, ‖x‖ ^ 2 ∂(κ : Measure (Rows 1 (2 ^ i - 1 + 1 + 1))) ≤
        (((2 ^ i - 1 + 1 : ℕ) : ℝ) + 1) * (1 + 4 * 2) ∧
      (i ≤ k → Seen (2 ^ i - 1) u (ε k) (ν k) κ) := by
    intro i k
    by_cases hik : i ≤ k
    · have hq : 2 ^ (k - i) * (2 ^ i - 1 + 1) = 2 ^ k - 1 + 1 := by
        rw [hpow, hpow, ← pow_add, Nat.sub_add_cancel hik]
      have hm := coarse_meas (S := even (2 ^ k - 1)) (D := D k) (m := 2 ^ i - 1 + 1)
        (q := 2 ^ (k - i))
      have hS := even_schedule (2 ^ k - 1)
      have h2 := coarse_memLp (m := 2 ^ i - 1 + 1) (q := 2 ^ (k - i)) hS (hD k).sq
      have hc : Continuous fun x : Rows 1 (2 ^ i - 1 + 1 + 1) => ‖x‖ ^ 2 := by fun_prop
      refine ⟨⟨_, Measure.isProbabilityMeasure_map hm.aemeasurable⟩, ?_, ?_,
        fun _ => seen_coarse (hD k) hq⟩
      · exact (integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).2
          (h2.integrable_norm_pow two_ne_zero)
      · change ∫ x, ‖x‖ ^ 2 ∂((inputs (2 ^ k - 1 + 1 + 1) (even (2 ^ k - 1))).map _) ≤ _
        rw [integral_map hm.aemeasurable hc.aestronglyMeasurable]
        refine coarse_sq hS (hD k).sq (by rw [hq]; omega) (fun j hj => ?_) (hD2 k)
        have hj' : 2 ^ (k - i) * (j + 1) ≤ 2 ^ k - 1 + 1 := by
          rw [← hq]; exact Nat.mul_le_mul_left _ hj
        have hj'' : 2 ^ (k - i) * j ≤ 2 ^ k - 1 + 1 :=
          (Nat.mul_le_mul_left _ (Nat.le_succ j)).trans hj'
        rw [even_apply _ hj', even_apply _ hj'']
        have hN : (0 : ℝ) < ((2 ^ k - 1 : ℕ) : ℝ) + 1 := by positivity
        have a1 : ((2 ^ (k - i) * (j + 1) : ℕ) : ℝ) / (((2 ^ k - 1 : ℕ) : ℝ) + 1) ≤ 1 := by
          rw [div_le_one hN]; exact_mod_cast hj'
        have a2 : 0 ≤ ((2 ^ (k - i) * j : ℕ) : ℝ) / (((2 ^ k - 1 : ℕ) : ℝ) + 1) := by positivity
        linarith
    · refine ⟨⟨Measure.dirac 0, inferInstance⟩, integrable_dirac (by simp), ?_,
        fun h => absurd h hik⟩
      change ∫ x, ‖x‖ ^ 2 ∂(Measure.dirac (0 : Rows 1 (2 ^ i - 1 + 1 + 1))) ≤ _
      rw [integral_dirac]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  choose κ k1 k2 k3 using hview
  choose ρ hρ using fun i => Access.limit_exists l (k1 i) (k2 i)
  -- all coarse limits have the same output
  have hout : ∀ i, Tendsto ν l (𝓝 ((ρ i).map (f := Access.out u)
      (by unfold Access.out Access.incr Access.disp; fun_prop : Continuous (Access.out u)
        ).aemeasurable)) := by
    intro i
    have hc : Continuous (Access.out u : Rows 1 (2 ^ i - 1 + 1 + 1) → Fin 1 → ℝ) := by
      unfold Access.out Access.incr Access.disp; fun_prop
    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous (κ i) (ρ i) (hρ i) hc
    refine h1.congr' (((eventually_ge_atTop i).filter_mono hl).mono fun k hk => ?_)
    exact Subtype.ext (k3 i k hk).law
  have hsame : ∀ i, (ρ i : Measure (Rows 1 (2 ^ i - 1 + 1 + 1))).map (Access.out u) =
      (ρ 0 : Measure (Rows 1 (2 ^ 0 - 1 + 1 + 1))).map (Access.out u) := fun i => by
    have h := tendsto_nhds_unique (hout i) (hout 0)
    exact congrArg (fun μ : ProbabilityMeasure (Fin 1 → ℝ) => (μ : Measure (Fin 1 → ℝ))) h
  set μ := (ρ 0 : Measure (Rows 1 (2 ^ 0 - 1 + 1 + 1))).map (Access.out u) with hμ
  have hμP : IsProbabilityMeasure μ :=
    Measure.isProbabilityMeasure_map (Access.measurable_out u).aemeasurable
  refine ⟨μ, ⟨hμP, fun η hη => ?_⟩, ?_⟩
  · -- close to the region
    obtain ⟨η', hη0, hη'⟩ : ∃ η' : ℝ, 0 < η' ∧ ENNReal.ofReal η' < η := by
      rcases eq_or_ne η ∞ with rfl | h
      · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
      · have h1 := ENNReal.toReal_pos hη.ne' h
        refine ⟨η.toReal / 2, by positivity, ?_⟩
        rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) h]; linarith
    set M := 6 + 8 * u ^ 2 with hM
    have hM0 : 0 < M := by positivity
    set e := min (1 / 2) ((η' / 2) ^ 2 / M) with he
    have he0 : 0 < e := lt_min (by norm_num) (by positivity)
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (2 / e) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨ν', n1, n2⟩ := limit_near he0 l (hρ i) (k1 i) (k2 i) hεl
      (((eventually_ge_atTop i).filter_mono hl).mono fun k hk => k3 i k hk) (by
        rw [hpowR, div_le_iff₀ (by positivity)]
        rw [div_lt_iff₀ he0] at hi; linarith) ((min_le_left _ _).trans_lt (by norm_num))
    rw [hsame i] at n2
    refine ⟨ν', n1, n2.trans_lt (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hη')⟩
    have h1 : √(e * M) ≤ η' / 2 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have := min_le_right (1 / 2) ((η' / 2) ^ 2 / M)
      rwa [← he, le_div_iff₀ hM0] at this
    linarith
  · -- the band stays empty
    set F : Set (Fin 1 → ℝ) := {x | (1 + θ) * a ≤ |x 0|} with hF
    have hFc : IsClosed F := isClosed_le continuous_const (by fun_prop)
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (hout 0) hFc
    have h2 : ∀ k, (ν k : Measure (Fin 1 → ℝ)) F = 1 := fun k => by
      change ((inputs (2 ^ k - 1 + 1 + 1) (even (2 ^ k - 1))).map (outcome u (D k))) F = 1
      rw [Measure.map_apply (outcome_meas (hD k)) hFc.measurableSet]
      have : outcome u (D k) ⁻¹' F = univ := eq_univ_of_forall fun p => (hD k).out p
      rw [this, measure_univ]
    simp_rw [h2] at h1
    rw [limsup_const] at h1
    have h3 : μ F = 1 := le_antisymm prob_le_one h1
    exact (prob_compl_eq_zero_iff hFc.measurableSet).2 h3

end Band
