import Envelope

noncomputable section
namespace Multi.Game
variable {S K : Type*} [Nonempty S] [Nonempty K] (G : Game S K)

theorem root_lipschitz : LipschitzWith 1 G.root := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have aux (a b : ℝ) (h : a ≤ b) :
      dist (G.root a) (G.root b) ≤ dist a b := by
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (G.increasing.monotone h))]
    linarith [G.shift a b h]
  simp only [NNReal.coe_one, one_mul]
  rcases le_total x y with h|h
  · exact aux x y h
  · simpa [dist_comm] using aux y x h

theorem strict : StrictMono G.threshold := by
  intro x y h
  unfold threshold
  nlinarith [G.pos x,G.increasing h]

theorem inverse {δ : ℝ} (hd : 0 < δ) : ∃! t, G.threshold t = δ := by
  have hs := Real.sqrt_pos_of_pos hd
  obtain ⟨t,ht⟩ := G.large (Real.sqrt δ)
  obtain ⟨z,hz,small⟩ := G.stop t (Real.sqrt δ) hs
  obtain ⟨s⟩ := ‹Nonempty S›
  have hz' := (G.le_worst s z).trans (ciSup_le (small s))
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc hz.le G.root_lipschitz.continuous.continuousOn
    (show Real.sqrt δ ∈ Set.Icc (G.root z) (G.root t) from
      ⟨hz',ht.le.trans (G.lower t)⟩)
  have eq : G.threshold x = δ := by rw [threshold,hx,Real.sq_sqrt hd.le]
  exact ⟨x,eq,fun y hy => G.strict.injective (hy.trans eq.symm)⟩

theorem stronger {t δ : ℝ} (hd : G.threshold t < δ) :
    ∃ t' > t, ∃ s, (G.worst s t')^2 < δ := by
  have hs : G.root t < Real.sqrt δ := Real.lt_sqrt_of_sq_lt hd
  let b := (Real.sqrt δ - G.root t)/2
  have hb : 0 < b := by unfold b; linarith
  have h : G.root (t+b) < Real.sqrt δ := by
    have hu := G.shift t (t+b) (le_add_of_nonneg_right hb.le)
    dsimp [b] at *
    linarith
  have hex : ∃ s, G.worst s (t+b) < Real.sqrt δ := by
    by_contra! bad
    exact h.not_ge (le_ciInf bad)
  obtain ⟨s,hw⟩ := hex
  refine ⟨t+b,by linarith,s,?_⟩
  exact (Real.lt_sqrt ((G.pos _).le.trans (G.le_worst _ _))).mp hw

end Multi.Game
#print axioms Multi.Game.root_lipschitz
#print axioms Multi.Game.strict
#print axioms Multi.Game.inverse
#print axioms Multi.Game.stronger
