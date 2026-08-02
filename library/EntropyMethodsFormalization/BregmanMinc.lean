import EntropyMethodsFormalization.BregmanPositiveRowCase
import EntropyMethodsFormalization.BregmanZeroRowCase

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanMinc]
theorem BregmanMinc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ZeroOneMatrix A) :
    ((∃ i : Fin n, (BregmanRowSupport A i).card = 0) → Matrix.permanent A = 0) ∧
      ((∀ i : Fin n, 0 < (BregmanRowSupport A i).card) →
        ((Matrix.permanent A : ℕ) : ℝ) ≤
          (Finset.univ : Finset (Fin n)).prod fun i =>
            Real.rpow (Nat.factorial (BregmanRowSupport A i).card : ℝ)
              (((BregmanRowSupport A i).card : ℝ)⁻¹)) := by
-- BODY
  constructor
  · intro hzero
    exact BregmanZeroRowCase A h01 hzero
  · intro hpos
    exact BregmanPositiveRowCase A h01 hpos

end EntropyMethodsFormalization
