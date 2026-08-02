import Tablet.FinitePushforward

-- [TABLET NODE: FiniteMarginalLeft]
noncomputable def FiniteMarginalLeft {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : FiniteProbabilityLaw S :=
-- BODY
  FinitePushforward p Prod.fst
