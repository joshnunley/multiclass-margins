import Determinant

/-! Large overlaps for one label. D=I-RRᵀ and V is the basis of that
label's normals. H_i is H_a(q_i)/p for a retained match and zero
otherwise. α below is the scaled load p n/(d-2r-1). -/
noncomputable section
namespace Multi.Rare
open Matrix Finset Real
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem partner {E : Type*} [NormedAddCommGroup E] {x w v : E} (sep : 1 ≤ ‖w-v‖)
    (hw : ‖w-x‖ < 1/2) (hv : ‖v-x‖ < 1/2) : False := by
  rw [norm_sub_rev] at hv
  linarith [norm_sub_le_norm_sub_add_norm_sub w x v]

theorem label_exponent {L A c κ C B a α F : ℝ} (P : Cutoff L A c κ C B a)
    (D V : Matrix ι ι ℝ) (hD : D.PosDef) (hV : IsUnit V)
    (hc : 0 ≤ c) (cost : 2-log V.det ≤ c) (hα : α ≤ A)
    (large : log D.det/2 ≤ -2)
    (J : Finset ι) (q H : ι → ℝ)
    (bound : F ≤ (∑ i, α*H i)+1)
    (diag : ∀ i, (Vᵀ*D*V) i i ≤ 1)
    (outside : ∀ i ∉ J, H i=0)
    (matched : ∀ i ∈ J, (Vᵀ*D*V) i i ≤ 1-(q i)^2)
    (nonneg : ∀ i ∈ J, 0 ≤ H i)
    (endpt : ∀ i ∈ J, log (1-(q i)^2)/2 ≤ -c-1)
    (loss : ∀ i ∈ J, H i ≤ 1-κ*min (a*√(1-(q i)^2)) 1)
    (density : ∀ i ∈ J, H i ≤ exp (-(a^2)*(1-q i)/4)) :
    F + log D.det/2 ≤ -1 := by
  by_cases active : J.Nonempty
  · obtain ⟨j,hj⟩ := active
    let W := Vᵀ*D*V
    obtain ⟨hw,he⟩ := change_basis hD hV
    let f := fun i => α*H i + log (W i i)/2
    have aux (i) (hi : i ∈ J) : f i ≤ -c := by
      have hp : 0 < W i i := hw.diag_pos
      have hq := hp.trans_le (matched i hi)
      have h := P.overlap hα (nonneg i hi) (sub_pos.mp hq) (loss i hi)
        (density i hi) (endpt i hi)
      unfold f
      linarith [log_le_log hp (matched i hi)]
    have hn (i) : f i ≤ 0 := by
      by_cases hi : i ∈ J
      · exact (aux i hi).trans (neg_nonpos.mpr hc)
      · have hl := log_nonpos (show 0 ≤ W i i from hw.diag_pos.le) (diag i)
        simp only [f,outside i hi,mul_zero,zero_add]
        linarith
    have hs : (∑ i, f i) ≤ -c := by
      rw [← add_sum_erase _ f (mem_univ j)]
      exact (add_le_of_nonpos_right (sum_nonpos fun i _ => hn i)).trans (aux j hj)
    dsimp [f] at hs
    rw [sum_add_distrib,← sum_div] at hs
    unfold W at hs
    linarith [hadamard hw]
  · have hs : ∑ i, α*H i = 0 := by
      apply sum_eq_zero
      intro i _
      rw [outside i (fun hi => active ⟨_,hi⟩),mul_zero]
    linarith

end Multi.Rare
#print axioms Multi.Rare.partner
#print axioms Multi.Rare.label_exponent
