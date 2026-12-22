import Retrace
import Access.Cells
/-! A traced law gives a displacement on every path of its clock. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Rows gauss Schedule)
variable {r : ℕ} (Δ : Simplex r) {t u η : ℝ} {J : ℕ} {T : ℕ → Mt r}

theorem tail_rows (σ : ℝ) (i : ℕ) (x : Rows r (J + 1)) :
    ofLp (∑ j ∈ Finset.Ico (i + 1) (J + 1), ct j (rowRec Δ σ J x)) = ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0 := by
  let F : ℕ → Fin r → ℝ := fun j => if h : j < J + 1 then x.2 ⟨j, h⟩ else 0
  have h1 : ∑ j : Fin (J + 1), (if i < j.1 then x.2 j else 0) = ∑ j ∈ Finset.range (J + 1), if i < j then F j else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if i < j then F j else 0)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F, dif_pos j.2]
  rw [h1, ← Finset.sum_filter, ofLp_sum]
  have h2 : (Finset.range (J + 1)).filter (i < ·) = Finset.Ico (i + 1) (J + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_Ico.mp hj).2
  rw [rowRec_ct Δ σ J hj']; simp only [F, dif_pos hj']

theorem head_rows {σ : ℝ} (hσ : σ ≠ 0) (x : Rows r (J + 1)) :
    σ⁻¹ • ∑ k ∈ Finset.range (J + 1), nz k (rowRec Δ σ J x) = toLp 2 (∑ j, x.1 j) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => nz k (rowRec Δ σ J x)), Finset.smul_sum, toLp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rowRec_nz Δ σ J j.2, smul_smul, inv_mul_cancel₀ hσ, one_smul]

variable {ρ : Measure (Rows r (J + 1))} (h0 : 0 < η) (h1 : η < 1) (hJ : 0 < J) (h : Traced Δ t u (η ^ 2) J T ρ)
  {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow (track h0.le h1.le hJ h.first h.sched) (coin r) μ)

theorem floor_date {s : ℝ} (hs : 0 ≤ s) : ((⌊((J + J : ℕ):ℝ) * s⌋₊ : ℕ):ℝ) / ((J + J : ℕ):ℝ) ≤ s ∧ s ≤ ((⌊((J + J : ℕ):ℝ) * s⌋₊ + 1 : ℕ):ℝ) / ((J + J : ℕ):ℝ) ∨ J = 0 := by
  rcases Nat.eq_zero_or_pos J with hJ | hJ
  · exact Or.inr hJ
  left
  have hM : (0:ℝ) < ((J + J : ℕ):ℝ) := by exact_mod_cast (by omega : 0 < J + J)
  constructor
  · rw [div_le_iff₀ hM, mul_comm]; exact Nat.floor_le (by positivity)
  · rw [le_div_iff₀ hM, mul_comm]; push_cast; exact_mod_cast (Nat.lt_floor_add_one _).le

theorem known_le {k : ℕ} {s : ℝ} (hk : ((k:ℕ):ℝ) / ((J + J : ℕ):ℝ) ≤ s) : Y.known (J + J) (k + 1) ≤ Y.F s := Y.F.mono hk

include hJ in
/-- **The displacement copied from a traced law.** -/
theorem copied : ∃ X : Ω → Ev r, Measurable[Y.F (1 / 2)] X ∧ MemLp X 2 μ ∧
    (∀ P : Price r, size Y P X ≤ Real.sqrt ((1 + η) * budget (track h0.le h1.le hJ h.first h.sched) P)) ∧
    ∀ᵐ ω ∂μ, (Real.sqrt (1 - η))⁻¹ • Y.B (1 / 2) ω + u • X ω ∈ Δ.cone (lab (Y.mark ω)) t := by
  have hP := h.prob
  have hM : 0 < J + J := by omega
  set σ := Real.sqrt (1 - η) with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  let W : Walk (J + 1) ((track h0.le h1.le hJ h.first h.sched).step (J + J)) (coin r) μ := trunc (Y.walk hM) (by omega)
  obtain ⟨w, hw, hlaw⟩ := W.simulate (h.plan σ fun k hk => track_step h0.le h1.le hJ h.first h.sched hk)
  have hB := W.build_all hw
  have hR := rowRec_meas Δ σ J
  have hmono : Monotone (Y.known (J + J)) := (Y.walk hM).mono
  have hwG {j k : ℕ} (hjk : j ≤ k) (hj : j ≤ J + 1) : Measurable[Y.known (J + J) k] (w j) := (hw j hj).mono (hmono hjk) le_rfl
  -- integrals of controls
  have hLw (k) (hk : k < J + 1) : MemLp (w k) 2 μ := by
    have h3 : MemLp (ct k) 2 (ρ.map (rowRec Δ σ J)) := by
      rw [memLp_map_measure_iff (ct_cont k).aestronglyMeasurable hR.aemeasurable]
      refine (memLp_congr_ae (Eventually.of_forall fun x => rowRec_ct Δ σ J hk x)).mpr ?_
      have h4 : MemLp (fun x : Rows r (J + 1) => x.2 ⟨k, hk⟩) 2 ρ := Access.memLp_mark h.sq _
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin r => ℝ)).symm.toContinuousLinearMap.comp_memLp' h4
    rw [← hlaw, memLp_map_measure_iff (ct_cont k).aestronglyMeasurable hB.aemeasurable] at h3
    exact (memLp_congr_ae (Eventually.of_forall fun ω => W.build_ct w hk.le ω)).mp h3
  let X (i : ℕ) (ω : Ω) : Ev r := ∑ j ∈ Finset.Ico i (J + 1), w j ω
  have hXL (i) : MemLp (X i) 2 μ := memLp_finsetSum _ fun j hj => hLw j (Finset.mem_Ico.mp hj).2
  have hXb (i : ℕ) (ω : Ω) : ∑ j ∈ Finset.Ico i (J + 1), ct j (W.build (J + 1) (J + 1 + 1) w ω) = X i ω :=
    Finset.sum_congr rfl fun j hj => W.build_ct w (Finset.mem_Ico.mp hj).2.le ω
  have hsum_cont (i : ℕ) : Continuous fun z : Rec (Ev (r + 1)) r (J + 1) => ∑ j ∈ Finset.Ico i (J + 1), ct j z :=
    continuous_finsetSum _ fun j _ => ct_cont j
  have hsec {i : ℕ} (hi : i < J + 1) : Below (second μ (X (i + 1))) ((1 - T (i + 1)) + η ^ 2 • 1) := by
    have hTh : ((1 - T (i + 1)) + η ^ 2 • (1 : Mt r)).IsHermitian :=
      ((h.sched.le_one hi).add (PosSemidef.one.smul (sq_nonneg η))).isHermitian
    refine below_dot (hXL _) hTh fun a => ?_
    have hf : Continuous fun z : Rec (Ev (r + 1)) r (J + 1) => (a ⬝ᵥ ofLp (∑ j ∈ Finset.Ico (i + 1) (J + 1), ct j z)) ^ 2 := by
      have c3 : Continuous fun x : Ev r => ofLp x := PiLp.continuous_ofLp 2 _
      unfold dotProduct
      exact (continuous_finsetSum _ fun l _ => continuous_const.mul ((continuous_apply l).comp (c3.comp (hsum_cont (i + 1))))).pow 2
    have h3 := integral_map (μ := μ) hB.aemeasurable (f := fun z => (a ⬝ᵥ ofLp (∑ j ∈ Finset.Ico (i + 1) (J + 1), ct j z)) ^ 2) hf.aestronglyMeasurable
    rw [hlaw, integral_map hR.aemeasurable hf.aestronglyMeasurable] at h3
    simp_rw [hXb, tail_rows] at h3
    rw [← h3]
    refine (h.late i hi a).trans (le_of_eq ?_)
    rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  have hX1 : Measurable[Y.F (1 / 2)] (X 1) := by
    have h3 : Measurable[Y.known (J + J) (J + 1)] (X 1) :=
      Finset.measurable_sum _ fun j hj => hwG (Finset.mem_Ico.mp hj).2.le (Finset.mem_Ico.mp hj).2.le
    exact h3.mono (known_le Δ h0 h1 hJ h Y (half_eq hJ).le) le_rfl
  refine ⟨X 1, hX1, hXL 1, fun P => Real.sqrt_le_sqrt ?_, ?_⟩
  · refine cost_dom Y P (hXL 1) (by linarith) (fun M hM' => ?_) fun M hM' s hs0 hs1 => ?_
    · have h3 := hsec (Nat.succ_pos J) M hM'
      rw [zero_add, h.first, sub_zero] at h3
      refine h3.trans ?_
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul]
      have h4 : η ^ 2 ≤ η := by nlinarith
      have := mul_le_mul_of_nonneg_right h4 hM'.trace_nonneg
      linarith
    · rcases lt_or_ge ⌊((J + J : ℕ):ℝ) * s⌋₊ J with hk | hk
      · set k := ⌊((J + J : ℕ):ℝ) * s⌋₊ with hkd
        obtain ⟨f1, f2⟩ := (floor_date hs0).resolve_right hJ.ne'
        rw [← hkd] at f1 f2
        let H (ω : Ω) : Ev r := ∑ j ∈ Finset.Ico 1 (k + 2), w j ω
        have hHm : Measurable[Y.F s] H := by
          have h3 : Measurable[Y.known (J + J) (k + 1)] H :=
            Finset.measurable_sum _ fun j hj => hwG (by have := (Finset.mem_Ico.mp hj).2; omega) (by have := (Finset.mem_Ico.mp hj).2; omega)
          exact h3.mono (known_le Δ h0 h1 hJ h Y f1) le_rfl
        have hHL : MemLp H 2 μ := memLp_finsetSum _ fun j hj => hLw j (by have := (Finset.mem_Ico.mp hj).2; omega)
        have e1 : X 1 - H = X (k + 2) := by
          funext ω
          simp only [Pi.sub_apply, X, H]
          rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ k + 2) (by omega : k + 2 ≤ J + 1), add_sub_cancel_left]
        have h3 := res_pred Y (hXL 1) hHL hHm M hM'
        rw [e1] at h3
        refine h3.trans ((hsec (i := k + 1) (by omega) M hM').trans ?_)
        have h4 := (track h0.le h1.le hJ h.first h.sched).mono s _ hs0 f2 (frac_mem hM (by omega)).2
        rw [track_at h0.le h1.le hJ h.first h.sched (by omega : k + 1 ≤ J)] at h4
        have h5 := h.sched.nonneg (show k + 1 + 1 ≤ J + 1 by omega)
        have h6 : (1 + η) * (M * (1 - (track h0.le h1.le hJ h.first h.sched).S s)).trace = (M * ((1 + η) • (1 - (track h0.le h1.le hJ h.first h.sched).S s))).trace := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
        rw [h6]
        refine below_psd ?_ M hM'
        have e2 : (1 + η) • (1 - (track h0.le h1.le hJ h.first h.sched).S s) - (1 - T (k + 1 + 1) + η ^ 2 • 1) =
            (1 + η) • ((1 - η) • T (k + 1 + 1) - (track h0.le h1.le hJ h.first h.sched).S s) + ((η * (1 - η)) • (1 : Mt r) + η ^ 2 • T (k + 1 + 1)) := by module
        rw [e2]
        exact (h4.smul (by linarith)).add ((PosSemidef.one.smul (mul_nonneg h0.le (by linarith))).add (h5.smul (sq_nonneg η)))
      · obtain ⟨f1, _⟩ := (floor_date hs0).resolve_right hJ.ne'
        have h3 : (1:ℝ) / 2 ≤ s := by rw [← half_eq hJ]; exact (frac_mono _ hk).trans f1
        have h4 := res_pred Y (hXL 1) (hXL 1) (hX1.mono (Y.F.mono h3) le_rfl) M hM'
        have e : second μ (X 1 - X 1) = 0 := by rw [sub_self]; ext i j; simp [second]
        rw [e, Matrix.mul_zero, Matrix.trace_zero] at h4
        refine h4.trans (mul_nonneg (by linarith) (trace_mul_nonneg hM' ?_))
        rw [← (track h0.le h1.le hJ h.first h.sched).last]
        exact (track h0.le h1.le hJ h.first h.sched).mono s 1 hs0 hs1 le_rfl
  · -- the outputs
    let f (z : Rec (Ev (r + 1)) r (J + 1)) : Ev r := σ⁻¹ • ∑ k ∈ Finset.range (J + 1), nz k z + u • ∑ j ∈ Finset.Ico 1 (J + 1), ct j z
    have hf : Continuous f := by
      have c1 : Continuous fun z : Rec (Ev (r + 1)) r (J + 1) => ∑ k ∈ Finset.range (J + 1), nz k z := continuous_finsetSum _ fun k _ => nz_cont k
      exact Continuous.add (c1.const_smul σ⁻¹) ((hsum_cont 1).const_smul u)
    have hA : MeasurableSet {z | f z ∈ Δ.cone (lab z.1) t} := by
      have e : {z | f z ∈ Δ.cone (lab z.1) t} = ⋃ l, ((lab ∘ Prod.fst) ⁻¹' {l} ∩ f ⁻¹' Δ.cone l t) := by ext z; simp
      rw [e]
      exact MeasurableSet.iUnion fun l => ((lab_meas.comp measurable_fst) (measurableSet_singleton l)).inter (hf.measurable (Δ.cone_closed l t).measurableSet)
    have h3 : ∀ᵐ z ∂(ρ.map (rowRec Δ σ J)), z ∈ {z | f z ∈ Δ.cone (lab z.1) t} := by
      refine (ae_map_iff hR.aemeasurable hA).mpr ?_
      filter_upwards [h.on] with x hx
      have e1 : (rowRec Δ σ J x).1 = tag (name Δ (x.2 0)) := rfl
      have e2 : f (rowRec Δ σ J x) = toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1), if 0 < j.1 then x.2 j else 0) := by
        simp only [f]
        rw [head_rows Δ hσ0.ne', toLp_add, toLp_smul, ← tail_rows Δ σ 0 x]
      show f (rowRec Δ σ J x) ∈ Δ.cone (lab (rowRec Δ σ J x).1) t
      rw [e1, lab_tag, e2]; exact hx
    rw [← hlaw] at h3
    filter_upwards [(ae_map_iff hB.aemeasurable hA).mp h3] with ω hω
    have e3 : ∑ k ∈ Finset.range (J + 1), nz k (W.build (J + 1) (J + 1 + 1) w ω) = Y.B (1 / 2) ω := by
      have e4 : ∑ k ∈ Finset.range (J + 1), nz k (W.build (J + 1) (J + 1 + 1) w ω) = ∑ k ∈ Finset.range (J + 1), Y.incr (J + J) k ω := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.mp hk
        rw [nz, dif_pos hk']; exact if_pos hk'
      rw [e4, Finset.sum_range_succ']
      have h5 := Finset.sum_range_sub (fun k : ℕ => Y.B ((k:ℝ) / ((J + J : ℕ):ℝ)) ω) J
      rw [half_eq hJ, Nat.cast_zero, zero_div] at h5
      have h6 : ∑ i ∈ Finset.range J, Y.incr (J + J) (i + 1) ω = Y.B (1 / 2) ω - Y.B 0 ω := by rw [← h5]; rfl
      rw [h6]
      show Y.B (1 / 2) ω - Y.B 0 ω + Y.B 0 ω = _
      rw [sub_add_cancel]
    have h7 : σ⁻¹ • ∑ k ∈ Finset.range (J + 1), nz k (W.build (J + 1) (J + 1 + 1) w ω) + u • ∑ j ∈ Finset.Ico 1 (J + 1), ct j (W.build (J + 1) (J + 1 + 1) w ω) ∈
      Δ.cone (lab (Y.mark ω)) t := hω
    rwa [e3, hXb] at h7

include hJ in
/-- **A traced law bounds the restricted threshold on its clock.** -/
theorem refuted (hu : 0 ≤ u) {q t₀ : ℝ} (hq : 0 < q) (hqt : √2 * q ≤ t - t₀) (P : Price r) {ε : ℝ} (hε : 0 < ε) :
    ∃ D, Meets Y Δ t₀ D ∧ size Y P D ≤ (u * √(1 + η) + ((√(1 - η))⁻¹ - 1) + √(r * η) / q) * √(budget (track h0.le h1.le hJ h.first h.sched) P) + ε := by
  obtain ⟨X, x1, x2, x3, x4⟩ := copied Δ h0 h1 hJ h Y
  have hC := track_half h0.le h1.le hJ h.first h.sched
  obtain ⟨E, e1, e2, e3, e4⟩ := late_halt Y P h0 hC h1.le hq hε
  set V := budget (track h0.le h1.le hJ h.first h.sched) P with hV
  have hσ0 : 0 < √(1 - η) := Real.sqrt_pos.mpr (by linarith)
  have hσ1 : √(1 - η) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hb1 : Measurable[Y.F (1 / 2)] (Y.B (1 / 2)) := Y.adapted _ (by norm_num) (by norm_num)
  have hb2 : MemLp (Y.B (1 / 2)) 2 μ := by
    have h3 := (B_L Y).sub (diff_L Y (s := 1 / 2) (t := 1) (by norm_num) (by norm_num) le_rfl)
    simpa using h3
  have hF : Y.F (1 / 2) ≤ Y.F 1 := Y.F.mono (by norm_num)
  set κ := (√(1 - η))⁻¹ - 1 with hκ
  have hκ0 : 0 ≤ κ := sub_nonneg.mpr ((one_le_inv₀ hσ0).mpr hσ1)
  refine ⟨u • X + (κ • Y.B (1 / 2) + E), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((x1.mono hF le_rfl).const_smul u).add (((hb1.mono hF le_rfl).const_smul κ).add e1)
  · exact (x2.const_smul u).add ((hb2.const_smul κ).add e2)
  · filter_upwards [x4] with ω hω
    refine cone_near Δ hω (le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)) hqt)
    refine le_trans (le_of_eq ?_) (e3 ω)
    congr 1
    simp only [Pi.add_apply, Pi.smul_apply]
    rw [hκ, sub_smul, one_smul]
    abel
  · refine (size_add Y P (x2.const_smul u) ((hb2.const_smul κ).add e2)).trans ?_
    have s1 : size Y P (u • X) ≤ u * √(1 + η) * √V := by
      rw [size_smul Y P x2, abs_of_nonneg hu, mul_assoc, ← Real.sqrt_mul (by linarith)]
      exact mul_le_mul_of_nonneg_left (x3 P) hu
    have s2 : size Y P (κ • Y.B (1 / 2)) ≤ κ * √V := by
      rw [size_smul Y P hb2, abs_of_nonneg hκ0]
      exact mul_le_mul_of_nonneg_left (stopped_size Y P (by norm_num) (by norm_num) (track_zero h0.le h1.le hJ h.first h.sched) hb2) hκ0
    have s3 : √(r * η / q ^ 2 * V) = √(r * η) / q * √V := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hq.le]
    rw [s3] at e4
    have s4 := size_add Y P (hb2.const_smul κ) e2
    linarith

include h0 h1 hJ h in
/-- The restricted threshold is at most the squared ratio, up to errors that vanish with the slack. -/
theorem res_refuted (hr : 0 < r) (Z : Paths r) (hu : 0 ≤ u) {q t₀ : ℝ} (hq : 0 < q) (hqt : √2 * q ≤ t - t₀) :
    deltaRes Δ hr Z t₀ ≤ (u * √(1 + η) + ((√(1 - η))⁻¹ - 1) + √(r * η) / q) ^ 2 := by
  let C : Plan r := ⟨track h0.le h1.le hJ h.first h.sched, track_zero h0.le h1.le hJ h.first h.sched⟩
  set b := u * √(1 + η) + ((√(1 - η))⁻¹ - 1) + √(r * η) / q with hb
  have hσ0 : 0 < √(1 - η) := Real.sqrt_pos.mpr (by linarith)
  have hσ1 : √(1 - η) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩
  have hκ0 : 0 ≤ (√(1 - η))⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hσ0).mpr hσ1)
  have hb0 : 0 ≤ b := by positivity
  have hcost (C' : Plan r) (P : Price r) : 0 ≤ testCost Δ (Z.flow C') P t₀ :=
    div_nonneg (Real.iInf_nonneg fun D => (Z.flow C').cost_nonneg P D.2.2.1) (budget_pos P hr).le
  rw [deltaRes_eq]
  refine (ciInf_le ⟨0, ?_⟩ C).trans (ciSup_le fun P => ?_)
  · rintro _ ⟨C', rfl⟩; exact Real.iSup_nonneg fun P => hcost C' P
  have hV := budget_pos (C := C.1) P hr
  rw [testCost, div_le_iff₀ hV]
  set I := ⨅ D : {D // Meets (Z.flow C) Δ t₀ D}, (Z.flow C).cost P D.1 with hI
  have hI0 : 0 ≤ I := Real.iInf_nonneg fun D => (Z.flow C).cost_nonneg P D.2.2.1
  have h2 : √I ≤ b * √(budget C.1 P) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨D, d1, d2⟩ := refuted Δ h0 h1 hJ h (Z.flow C) hu hq hqt P hε
    refine le_trans (Real.sqrt_le_sqrt ?_) d2
    exact ciInf_le ⟨0, by rintro _ ⟨D, rfl⟩; exact (Z.flow C).cost_nonneg P D.2.2.1⟩ (⟨D, d1⟩ : {D // Meets (Z.flow C) Δ t₀ D})
  calc I = √I ^ 2 := (Real.sq_sqrt hI0).symm
    _ ≤ (b * √(budget C.1 P)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = b ^ 2 * budget C.1 P := by rw [mul_pow, Real.sq_sqrt hV.le]

/-- **Above the squared ratio there is no traced law with small slack.** -/
theorem slack_exists (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 ≤ u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ e > 0, ∀ (J : ℕ) (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))), 0 < J → ¬ Traced Δ t u e J T ρ := by
  have hc := (deltaRes_curve Δ hr Z).1
  obtain ⟨t₀, ht, hd0⟩ : ∃ t₀ < t, u ^ 2 < deltaRes Δ hr Z t₀ := by
    have h3 : ∀ᶠ s in 𝓝 t, u ^ 2 < deltaRes Δ hr Z s := hc.continuousAt.eventually_const_lt hd
    obtain ⟨s, hs, hs'⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
    exact ⟨s, hs', hs⟩
  have hs2 : 0 < √(2:ℝ) := by positivity
  set q := (t - t₀) / √2 with hq
  have hq0 : 0 < q := div_pos (by linarith) hs2
  have hlim : Tendsto (fun η : ℝ => (u * √(1 + η) + ((√(1 - η))⁻¹ - 1) + √(r * η) / q) ^ 2) (𝓝[>] 0) (𝓝 (u ^ 2)) := by
    have h4 : ContinuousAt (fun η : ℝ => (u * √(1 + η) + ((√(1 - η))⁻¹ - 1) + √(r * η) / q) ^ 2) 0 := by
      have h5 : ContinuousAt (fun η : ℝ => (√(1 - η))⁻¹) 0 := ContinuousAt.inv₀ (by fun_prop) (by simp)
      fun_prop
    have h6 := h4.tendsto
    simp only [add_zero, sub_zero, Real.sqrt_one, mul_one, inv_one, sub_self, mul_zero, Real.sqrt_zero, zero_div] at h6
    exact h6.mono_left nhdsWithin_le_nhds
  have h7 : ∀ᶠ η : ℝ in 𝓝[>] 0, η < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨η, ⟨h8, h9⟩, h10⟩ := (((hlim.eventually_lt_const hd0).and h7).and self_mem_nhdsWithin).exists
  have h10 : 0 < η := h10
  refine ⟨η ^ 2, by positivity, fun J T ρ hJ h => ?_⟩
  exact absurd (res_refuted Δ h10 h9 hJ h hr Z hu hq0 (by rw [hq, mul_div_cancel₀ _ hs2.ne'])) (not_le.mpr h8)
end Multi
#print axioms Multi.slack_exists
#print axioms Multi.refuted
#print axioms Multi.copied
