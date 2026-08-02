import EntropyMethodsFormalization.HypergraphPerfectMatching

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaBadEdges]
def LuriaBadEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V)
    (X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}) :
    Finset (Finset V) :=
-- BODY
  H.edges.filter fun f => ∃ e ∈ X.1, 1 < (f ∩ e).card

end EntropyMethodsFormalization
