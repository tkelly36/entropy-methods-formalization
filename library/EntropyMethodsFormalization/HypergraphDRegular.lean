import EntropyMethodsFormalization.FiniteHypergraph

namespace EntropyMethodsFormalization

-- [TABLET NODE: HypergraphDRegular]
def HypergraphDRegular {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (d : ℕ) : Prop :=
-- BODY
  ∀ v : V, (H.edges.filter fun e => v ∈ e).card = d

end EntropyMethodsFormalization
