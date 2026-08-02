import Tablet.FiniteMarginalLeft
import Tablet.FiniteMarginalRight

-- [TABLET NODE: FinitePairIndependence]
def FinitePairIndependence {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : Prop :=
-- BODY
  ∀ s t, p.mass (s, t) =
    (FiniteMarginalLeft p).mass s * (FiniteMarginalRight p).mass t
