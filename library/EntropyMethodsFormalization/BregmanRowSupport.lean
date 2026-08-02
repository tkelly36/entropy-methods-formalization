import EntropyMethodsFormalization.ZeroOneMatrix

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanRowSupport]
def BregmanRowSupport {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (i : Fin n) : Finset (Fin n) :=
-- BODY
  (Finset.univ : Finset (Fin n)).filter fun j => A i j = 1

end EntropyMethodsFormalization
