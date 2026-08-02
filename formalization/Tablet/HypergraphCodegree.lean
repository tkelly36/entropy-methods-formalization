import Tablet.FiniteHypergraph

-- [TABLET NODE: HypergraphCodegree]
def HypergraphCodegree {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (u v : V) : ℕ :=
-- BODY
  (H.edges.filter fun e => u ∈ e ∧ v ∈ e).card
