import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteMarginalRight]
noncomputable def FiniteMarginalRight {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : FiniteProbabilityLaw T :=
-- BODY
  FinitePushforward p Prod.snd

end EntropyMethodsFormalization
