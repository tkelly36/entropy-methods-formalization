import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteHypergraph]
structure FiniteHypergraph (V : Type*) [Fintype V] [DecidableEq V] where
-- BODY
  edges : Finset (Finset V)

end EntropyMethodsFormalization
