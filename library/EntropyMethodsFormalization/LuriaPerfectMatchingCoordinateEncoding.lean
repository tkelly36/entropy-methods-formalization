import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatchingCount
import EntropyMethodsFormalization.LuriaAvailableEdges

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaPerfectMatchingCoordinateEncoding]
theorem LuriaPerfectMatchingCoordinateEncoding {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (k : ℕ)
    (huniform : HypergraphKUniform H k) (hkpos : 0 < k)
    [DecidablePred (fun X : Finset (Finset V) => HypergraphPerfectMatching H X)]
    (available :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        LuriaAvailableEdges H X) :
    let encode :
        {X : Finset (Finset V) // HypergraphPerfectMatching H X} →
          V → Finset V :=
      fun X v => (available X).matchingEdge v
    Function.Injective encode ∧
      ((Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).image
        encode).card = HypergraphPerfectMatchingCount H := by
-- BODY
  classical
  dsimp
  have hinj :
      Function.Injective
        (fun X : {X : Finset (Finset V) // HypergraphPerfectMatching H X} =>
          fun v : V => (available X).matchingEdge v) := by
    intro X Y hXY
    apply Subtype.ext
    ext e
    constructor
    · intro heX
      have heH : e ∈ H.edges := X.2.1 heX
      have hcard : e.card = k := huniform e heH
      have hene : e.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have : e.card = 0 := by simp [hempty]
        omega
      rcases hene with ⟨v, hv⟩
      have hxedge : (available X).matchingEdge v = e :=
        (available X).matchingEdge_eq_of_mem v e heX hv
      have hyedge : (available Y).matchingEdge v = e := by
        have hcoord := congrFun hXY v
        dsimp at hcoord
        rw [hxedge] at hcoord
        exact hcoord.symm
      have hymem : (available Y).matchingEdge v ∈ Y.1 :=
        (available Y).matchingEdge_mem v
      simpa [hyedge] using hymem
    · intro heY
      have heH : e ∈ H.edges := Y.2.1 heY
      have hcard : e.card = k := huniform e heH
      have hene : e.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        have : e.card = 0 := by simp [hempty]
        omega
      rcases hene with ⟨v, hv⟩
      have hyedge : (available Y).matchingEdge v = e :=
        (available Y).matchingEdge_eq_of_mem v e heY hv
      have hxedge : (available X).matchingEdge v = e := by
        have hcoord := congrFun hXY v
        dsimp at hcoord
        rw [hyedge] at hcoord
        exact hcoord
      have hxmem : (available X).matchingEdge v ∈ X.1 :=
        (available X).matchingEdge_mem v
      simpa [hxedge] using hxmem
  constructor
  · exact hinj
  · have hinj' :
        Function.Injective
          (fun X : {X : Finset (Finset V) // HypergraphPerfectMatching H X} =>
            fun v : V => (available X).matchingEdge v) := by
      exact hinj
    rw [Finset.card_image_of_injective _ hinj']
    rw [HypergraphPerfectMatchingCount]
    rw [Finset.card_univ]
    exact Fintype.card_of_subtype
      (@Finset.filter (Finset (Finset V))
        (fun X => HypergraphPerfectMatching H X)
        (fun X => Classical.propDecidable (HypergraphPerfectMatching H X))
        H.edges.powerset)
      (by
        intro X
        constructor
        · intro hX
          exact (by
            simpa only [Finset.mem_filter] using hX :
              X ∈ H.edges.powerset ∧ HypergraphPerfectMatching H X).2
        · intro hX
          simpa only [Finset.mem_filter] using
            (And.intro (Finset.mem_powerset.mpr hX.1) hX))

end EntropyMethodsFormalization
