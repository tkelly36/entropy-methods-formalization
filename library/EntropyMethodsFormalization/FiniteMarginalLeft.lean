import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteMarginalLeft]
noncomputable def FiniteMarginalLeft {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : FiniteProbabilityLaw S :=
-- BODY
  FinitePushforward p Prod.fst

end EntropyMethodsFormalization
