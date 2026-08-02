import EntropyMethodsFormalization.HypergraphPerfectMatching

namespace EntropyMethodsFormalization

-- [TABLET NODE: HypergraphPerfectMatchingCount]
noncomputable def HypergraphPerfectMatchingCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) : ℕ := by
-- BODY
  classical
  exact ((H.edges.powerset).filter fun X => HypergraphPerfectMatching H X).card

end EntropyMethodsFormalization
