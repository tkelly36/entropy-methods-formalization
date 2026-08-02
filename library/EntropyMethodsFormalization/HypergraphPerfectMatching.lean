import EntropyMethodsFormalization.FiniteHypergraph

namespace EntropyMethodsFormalization

-- [TABLET NODE: HypergraphPerfectMatching]
def HypergraphPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) : Prop :=
-- BODY
  X ⊆ H.edges ∧
    (∀ e ∈ X, ∀ f ∈ X, e ≠ f → Disjoint e f) ∧
    X.biUnion id = (Finset.univ : Finset V)

end EntropyMethodsFormalization
