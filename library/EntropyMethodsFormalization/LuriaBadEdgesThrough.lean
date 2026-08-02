import EntropyMethodsFormalization.LuriaBadEdges

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaBadEdgesThrough]
def LuriaBadEdgesThrough {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V)
    (X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}) (v : V) :
    Finset (Finset V) :=
-- BODY
  (LuriaBadEdges H X).filter fun f => v ∈ f

end EntropyMethodsFormalization
