import EntropyMethodsFormalization.BregmanSupportedPermutations

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanPermanentSupportedPermutations]
lemma BregmanPermanentSupportedPermutations {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) (h01 : ZeroOneMatrix A) :
    Matrix.permanent A = (BregmanSupportedPermutations A).card := by
-- BODY
  classical
  rw [← Matrix.permanent_transpose A]
  simp only [Matrix.permanent, Matrix.transpose_apply, BregmanSupportedPermutations,
    BregmanRowSupport]
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro σ _hσ
  by_cases hsup : ∀ i : Fin n, A i (σ i) = 1
  · have hprod : (∏ i : Fin n, A i (σ i)) = 1 := by
      exact Finset.prod_eq_one (fun i _hi => hsup i)
    simp [hsup]
  · have hprod : (∏ i : Fin n, A i (σ i)) = 0 := by
      rw [Finset.prod_eq_zero_iff]
      push Not at hsup
      rcases hsup with ⟨i, hi⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      rcases h01 i (σ i) with hzero | hone
      · exact hzero
      · exact (hi hone).elim
    simp [hsup, hprod]

end EntropyMethodsFormalization
