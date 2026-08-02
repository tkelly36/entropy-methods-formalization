import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteConditionalIndependence]
def FiniteConditionalIndependence {S T U : Type*}
    [Fintype S] [Fintype T] [Fintype U]
    (p : FiniteProbabilityLaw (S × (T × U))) : Prop :=
-- BODY
  ∀ (t : T), (FinitePushforward p (fun x => x.2.1)).mass t ≠ 0 →
    ∀ (s : S) (u : U),
      FiniteConditionalMass (FinitePushforward p (fun x => ((x.1, x.2.2), x.2.1))) t (s, u) =
        FiniteConditionalMass (FinitePushforward p (fun x => (x.1, x.2.1))) t s *
        FiniteConditionalMass (FinitePushforward p (fun x => (x.2.2, x.2.1))) t u

end EntropyMethodsFormalization
