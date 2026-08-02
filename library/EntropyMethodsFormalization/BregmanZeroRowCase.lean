import EntropyMethodsFormalization.BregmanPermanentSupportedPermutations

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanZeroRowCase]
lemma BregmanZeroRowCase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ZeroOneMatrix A)
    (hzero : ∃ i : Fin n, (BregmanRowSupport A i).card = 0) :
    Matrix.permanent A = 0 := by
-- BODY
  classical
  rcases hzero with ⟨i, hi⟩
  have hi_empty : BregmanRowSupport A i = ∅ := Finset.card_eq_zero.mp hi
  have hsupp_empty : BregmanSupportedPermutations A = ∅ := by
    ext σ
    constructor
    · intro hσ
      have hsupported : ∀ k : Fin n, σ k ∈ BregmanRowSupport A k := by
        simpa [BregmanSupportedPermutations] using hσ
      have hmem_i : σ i ∈ BregmanRowSupport A i := by
        exact hsupported i
      simp [hi_empty] at hmem_i
    · intro hσ
      simp at hσ
  rw [BregmanPermanentSupportedPermutations A h01, hsupp_empty]
  simp

end EntropyMethodsFormalization
