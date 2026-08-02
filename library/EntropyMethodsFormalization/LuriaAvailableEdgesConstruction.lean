import EntropyMethodsFormalization.LuriaAvailableEdges

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableEdgesConstruction]
theorem LuriaAvailableEdgesConstruction {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V))
    (hmatching : HypergraphPerfectMatching H X) :
    Nonempty
      (LuriaAvailableEdges H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X})) := by
-- BODY
  classical
  let Xsub : {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
    ⟨X, hmatching⟩
  have hcover : X.biUnion id = (Finset.univ : Finset V) := hmatching.2.2
  have hexists_edge : ∀ v : V, ∃ e : Finset V, e ∈ X ∧ v ∈ e := by
    intro v
    have hv : v ∈ X.biUnion id := by
      rw [hcover]
      simp
    simpa [id] using Finset.mem_biUnion.mp hv
  let matchingEdge : V → Finset V := fun v => Classical.choose (hexists_edge v)
  have matchingEdge_mem : ∀ v : V, matchingEdge v ∈ X := by
    intro v
    exact (Classical.choose_spec (hexists_edge v)).1
  have vertex_mem_matchingEdge : ∀ v : V, v ∈ matchingEdge v := by
    intro v
    exact (Classical.choose_spec (hexists_edge v)).2
  have matchingEdge_eq_of_mem :
      ∀ (v : V) (e : Finset V), e ∈ X → v ∈ e → matchingEdge v = e := by
    intro v e he hv
    by_contra hne
    have hdisj : Disjoint (matchingEdge v) e :=
      hmatching.2.1 (matchingEdge v) (matchingEdge_mem v) e he hne
    have hv' : v ∈ matchingEdge v := vertex_mem_matchingEdge v
    exact Finset.disjoint_left.mp hdisj hv' hv
  let firstInMatchingEdge : (V → ℝ) → V → Prop :=
    fun priority v =>
      ∀ u ∈ matchingEdge v, u ≠ v → priority u < priority v
  let availableEdges : (V → ℝ) → V → Finset (Finset V) :=
    fun priority v =>
      H.edges.filter
        (fun f =>
          v ∈ f ∧ firstInMatchingEdge priority v ∧
            (f = matchingEdge v ∨
              f ∈ LuriaBadEdgesThrough H Xsub v ∨
              ∀ w ∈ f, w ≠ v →
                ∀ u ∈ matchingEdge w, priority u < priority v))
  let availableCount : (V → ℝ) → V → ℕ :=
    fun priority v =>
      if firstInMatchingEdge priority v then (availableEdges priority v).card else 1
  refine ⟨{
    matchingEdge := matchingEdge
    matchingEdge_mem := matchingEdge_mem
    vertex_mem_matchingEdge := vertex_mem_matchingEdge
    matchingEdge_eq_of_mem := matchingEdge_eq_of_mem
    firstInMatchingEdge := firstInMatchingEdge
    firstInMatchingEdge_iff := ?_
    availableEdges := availableEdges
    availableEdges_spec := ?_
    matchingEdge_available_of_first := ?_
    availableCount := availableCount
    availableCount_eq_one_of_not_first := ?_
    availableCount_eq_card_of_first := ?_
    availableCount_pos_of_first := ?_
  }⟩
  · intro priority v
    rfl
  · intro priority v f
    simp [availableEdges, Xsub]
  · intro priority v hfirst
    have hEdge : matchingEdge v ∈ H.edges := hmatching.1 (matchingEdge_mem v)
    simp [availableEdges, Xsub, hfirst, hEdge, vertex_mem_matchingEdge v]
  · intro priority v hnot
    simp [availableCount, hnot]
  · intro priority v hfirst
    simp [availableCount, hfirst]
  · intro priority v hfirst
    change 0 < (if firstInMatchingEdge priority v then (availableEdges priority v).card else 1)
    simp [hfirst]
    exact ⟨matchingEdge v, by
      have hEdge : matchingEdge v ∈ H.edges := hmatching.1 (matchingEdge_mem v)
      simp [availableEdges, Xsub, hfirst, hEdge, vertex_mem_matchingEdge v]⟩

end EntropyMethodsFormalization
