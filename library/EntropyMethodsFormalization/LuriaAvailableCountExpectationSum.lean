import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableCountExpectationSum]
theorem LuriaAvailableCountExpectationSum {V : Type*} [Fintype V]
    [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k d : ℕ)
    (huniform : HypergraphKUniform H k)
    (hregular : HypergraphDRegular H d)
    (hmatching : HypergraphPerfectMatching H X)
    (available :
      LuriaAvailableEdges H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X}))
    (experiment :
      LuriaPriorityExperiment H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X})
        k d huniform hregular available) :
    ∀ (v : V) (t : ℝ), 0 < experiment.firstEventProbability v t →
      experiment.conditionalExpectedAvailableCount v t =
        (H.edges.filter fun f => v ∈ f).sum
          (fun f => experiment.edgeAvailabilityProbability v t f) := by
-- BODY
  classical
  intro v t hfirstPos
  have hpoint :
      ∀ ω : experiment.PrioritySample,
        available.firstInMatchingEdge (experiment.priority ω) v →
          (available.availableCount (experiment.priority ω) v : ℝ) =
            (H.edges.filter fun f => v ∈ f).sum
              (fun f =>
                if f ∈ available.availableEdges (experiment.priority ω) v
                then (1 : ℝ) else 0) := by
    intro ω hfirst
    have hcount := available.availableCount_eq_card_of_first
      (experiment.priority ω) v hfirst
    rw [hcount]
    let A := available.availableEdges (experiment.priority ω) v
    let S := H.edges.filter fun f => v ∈ f
    have hsub : A ⊆ S := by
      intro f hf
      have hs := (available.availableEdges_spec (experiment.priority ω) v f).mp hf
      exact Finset.mem_filter.mpr ⟨hs.1, hs.2.1⟩
    have hcard :
        (A.card : ℝ) =
          S.sum (fun f => if f ∈ A then (1 : ℝ) else 0) := by
      have hfilter : S.filter (fun f => f ∈ A) = A := by
        ext f
        constructor
        · intro hf
          exact (Finset.mem_filter.mp hf).2
        · intro hf
          exact Finset.mem_filter.mpr ⟨hsub hf, hf⟩
      calc
        (A.card : ℝ) =
            ((S.filter (fun f => f ∈ A)).card : ℝ) := by
              rw [hfilter]
        _ =
            (S.filter (fun f => f ∈ A)).sum
              (fun _ => (1 : ℝ)) := by
              simp
        _ =
            S.sum
              (fun f => if f ∈ A then (1 : ℝ) else 0) := by
              rw [Finset.sum_filter]
    simpa [A] using hcard
  have hsum :=
    experiment.conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_first_eq
      v t (H.edges.filter fun f => v ∈ f)
      (fun ω => (available.availableCount (experiment.priority ω) v : ℝ))
      (fun f ω => f ∈ available.availableEdges (experiment.priority ω) v)
      (by
        intro f hf
        exact experiment.event_edgeAvailability v f)
      hfirstPos
      hpoint
  rw [experiment.conditionalExpectedAvailableCount_eq v t]
  rw [hsum]
  refine Finset.sum_congr rfl ?_
  intro f hf
  rw [experiment.edgeAvailabilityProbability_eq v t f]

end EntropyMethodsFormalization
