import EntropyMethodsFormalization.HypergraphCodegree

namespace EntropyMethodsFormalization

-- [TABLET NODE: HypergraphMaxCodegree]
def HypergraphMaxCodegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) : ℕ :=
-- BODY
  ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2).sup
    (fun p => HypergraphCodegree H p.1 p.2)

end EntropyMethodsFormalization
