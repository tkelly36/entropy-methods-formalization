import EntropyMethodsFormalization.LuriaBadEdgesThrough

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableEdges]
structure LuriaAvailableEdges {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V)
    (X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}) where
-- BODY
  matchingEdge : V → Finset V
  matchingEdge_mem : ∀ v : V, matchingEdge v ∈ X.1
  vertex_mem_matchingEdge : ∀ v : V, v ∈ matchingEdge v
  matchingEdge_eq_of_mem :
    ∀ (v : V) (e : Finset V), e ∈ X.1 → v ∈ e → matchingEdge v = e
  firstInMatchingEdge : (V → ℝ) → V → Prop
  firstInMatchingEdge_iff :
    ∀ (priority : V → ℝ) (v : V),
      firstInMatchingEdge priority v ↔
        ∀ u ∈ matchingEdge v, u ≠ v → priority u < priority v
  availableEdges : (V → ℝ) → V → Finset (Finset V)
  availableEdges_spec :
    ∀ (priority : V → ℝ) (v : V) (f : Finset V),
      f ∈ availableEdges priority v ↔
        f ∈ H.edges ∧ v ∈ f ∧ firstInMatchingEdge priority v ∧
          (f = matchingEdge v ∨
            f ∈ LuriaBadEdgesThrough H X v ∨
            ∀ w ∈ f, w ≠ v →
              ∀ u ∈ matchingEdge w, priority u < priority v)
  matchingEdge_available_of_first :
    ∀ (priority : V → ℝ) (v : V),
      firstInMatchingEdge priority v →
        matchingEdge v ∈ availableEdges priority v
  availableCount : (V → ℝ) → V → ℕ
  availableCount_eq_one_of_not_first :
    ∀ (priority : V → ℝ) (v : V),
      ¬ firstInMatchingEdge priority v → availableCount priority v = 1
  availableCount_eq_card_of_first :
    ∀ (priority : V → ℝ) (v : V),
      firstInMatchingEdge priority v →
        availableCount priority v = (availableEdges priority v).card
  availableCount_pos_of_first :
    ∀ (priority : V → ℝ) (v : V),
      firstInMatchingEdge priority v → 0 < availableCount priority v

end EntropyMethodsFormalization
