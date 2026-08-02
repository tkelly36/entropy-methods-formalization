import EntropyMethodsFormalization.FiniteMarginalLeft
import EntropyMethodsFormalization.FiniteMarginalRight

namespace EntropyMethodsFormalization

-- [TABLET NODE: FinitePairIndependence]
def FinitePairIndependence {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : Prop :=
-- BODY
  ∀ s t, p.mass (s, t) =
    (FiniteMarginalLeft p).mass s * (FiniteMarginalRight p).mass t

end EntropyMethodsFormalization
