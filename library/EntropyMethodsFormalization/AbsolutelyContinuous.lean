import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: AbsolutelyContinuous]
def AbsolutelyContinuous {S : Type*} [Fintype S]
    (q p : FiniteProbabilityLaw S) : Prop :=
-- BODY
  ∀ s, p.mass s = 0 → q.mass s = 0

end EntropyMethodsFormalization
