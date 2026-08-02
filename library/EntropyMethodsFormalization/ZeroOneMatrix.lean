import EntropyMethodsFormalization.Preamble
import Mathlib.LinearAlgebra.Matrix.Permanent

namespace EntropyMethodsFormalization

-- [TABLET NODE: ZeroOneMatrix]
def ZeroOneMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
-- BODY
  ∀ i j, A i j = 0 ∨ A i j = 1

end EntropyMethodsFormalization
