import Tablet.UniformEntropy
import Tablet.ConditionalEntropySupportBound
import Tablet.EntropyChainRule
import Tablet.UniformRelativeRank

-- [TABLET NODE: BregmanMinc]
theorem BregmanMinc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ∀ i j, A i j = 0 ∨ A i j = 1) :
    ((Matrix.permanent A : ℕ) : ℝ) ≤
      if ∃ i : Fin n, (∑ j : Fin n, A i j) = 0 then 0
      else
        ∏ i : Fin n,
          Real.rpow (Nat.factorial (∑ j : Fin n, A i j) : ℝ)
            (((∑ j : Fin n, A i j) : ℝ)⁻¹) := by
-- BODY
  sorry
