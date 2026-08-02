import EntropyMethodsFormalization.BregmanPositiveEntropyBound
import EntropyMethodsFormalization.BregmanPermanentSupportedPermutations

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanPositiveRowCase]
lemma BregmanPositiveRowCase {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ZeroOneMatrix A)
    (hpos : ∀ i : Fin n, 0 < (BregmanRowSupport A i).card) :
    ((Matrix.permanent A : ℕ) : ℝ) ≤
      (Finset.univ : Finset (Fin n)).prod fun i =>
        Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
          (((BregmanRowSupport A i).card : ℝ)⁻¹) := by
-- BODY
  classical
  let S : Finset (Equiv.Perm (Fin n)) := BregmanSupportedPermutations A
  let P : ℝ :=
    (Finset.univ : Finset (Fin n)).prod fun i =>
      Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
        (((BregmanRowSupport A i).card : ℝ)⁻¹)
  have hp :
      Matrix.permanent A = S.card := by
    simpa [S] using BregmanPermanentSupportedPermutations A h01
  have hfactor_pos :
      ∀ i : Fin n,
        0 < Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
          (((BregmanRowSupport A i).card : ℝ)⁻¹) := by
    intro i
    exact Real.rpow_pos_of_pos
      (by exact_mod_cast Nat.factorial_pos (BregmanRowSupport A i).card) _
  have hP_pos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (by
      intro i _hi
      exact hfactor_pos i)
  by_cases hS : S.Nonempty
  · have hlog_bound :
        Real.log (S.card : ℝ) ≤
          (Finset.univ : Finset (Fin n)).sum fun i =>
            Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
              ((BregmanRowSupport A i).card : ℝ) := by
      simpa [S] using BregmanPositiveEntropyBound A h01 hpos (by simpa [S] using hS)
    have hlog_P :
        Real.log P =
          (Finset.univ : Finset (Fin n)).sum fun i =>
            Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
              ((BregmanRowSupport A i).card : ℝ) := by
      dsimp [P]
      rw [Real.log_prod]
      · apply Finset.sum_congr rfl
        intro i _hi
        have hbase_pos :
            0 < (Nat.factorial (BregmanRowSupport A i).card : ℝ) := by
          exact_mod_cast Nat.factorial_pos (BregmanRowSupport A i).card
        rw [Real.log_rpow hbase_pos]
        ring
      · intro i _hi
        exact ne_of_gt (hfactor_pos i)
    have hS_card_pos : 0 < (S.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr hS
    have hS_le_P : (S.card : ℝ) ≤ P := by
      exact (Real.log_le_log_iff hS_card_pos hP_pos).mp (by simpa [hlog_P] using hlog_bound)
    calc
      ((Matrix.permanent A : ℕ) : ℝ) = (S.card : ℝ) := by rw [hp]
      _ ≤ P := hS_le_P
      _ =
          (Finset.univ : Finset (Fin n)).prod fun i =>
            Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
              (((BregmanRowSupport A i).card : ℝ)⁻¹) := rfl
  · have hcard_zero : S.card = 0 := by
      exact Nat.eq_zero_of_not_pos (by
        intro hcard_pos
        exact hS (Finset.card_pos.mp hcard_pos))
    have hP_nonneg : 0 ≤ P := le_of_lt hP_pos
    calc
      ((Matrix.permanent A : ℕ) : ℝ) = (0 : ℝ) := by
        rw [hp, hcard_zero]
        norm_num
      _ ≤ P := hP_nonneg
      _ =
          (Finset.univ : Finset (Fin n)).prod fun i =>
            Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
              (((BregmanRowSupport A i).card : ℝ)⁻¹) := rfl

end EntropyMethodsFormalization
