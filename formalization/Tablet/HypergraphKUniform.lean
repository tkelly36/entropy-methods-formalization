import Tablet.FiniteHypergraph

-- [TABLET NODE: HypergraphKUniform]
def HypergraphKUniform {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (k : ℕ) : Prop :=
-- BODY
  ∀ e ∈ H.edges, e.card = k
