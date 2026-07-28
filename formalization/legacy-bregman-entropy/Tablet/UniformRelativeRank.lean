import Tablet.FiniteProbability

-- [TABLET NODE: UniformRelativeRank]
lemma UniformRelativeRank {I : Type*} [Fintype I] [DecidableEq I]
    (T : Finset I) (i : I) (hi : i ∈ T) :
    ∀ k : ℕ, 1 ≤ k → k ≤ T.card →
      Fintype.card {ρ : I ≃ Fin (Fintype.card I) //
        Fintype.card {j : I // j ∈ T ∧ (ρ i).val ≤ (ρ j).val} = k} * T.card =
        Fintype.card (I ≃ Fin (Fintype.card I)) := by
-- BODY
  sorry
