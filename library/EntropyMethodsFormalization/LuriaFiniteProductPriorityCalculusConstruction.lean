import EntropyMethodsFormalization.LuriaFiniteProductPriorityCalculus
import EntropyMethodsFormalization.LuriaFiniteProductPriorityDisintegrationStageConstruction

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityCalculusConstruction]
theorem LuriaFiniteProductPriorityCalculusConstruction {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty (LuriaFiniteProductPriorityCalculus.{u, u, u} matchingEdge) := by
-- BODY
  classical
  obtain ⟨stage⟩ :=
    LuriaFiniteProductPriorityDisintegrationStageConstruction.{u, u}
      (V := V) matchingEdge
  refine ⟨
    { PrioritySample := stage.C.PrioritySample
      priority := stage.C.priority
      conditionalProbabilityGivenAlpha := stage.C.conditionalProbabilityGivenAlpha
      conditionalProbabilityGivenAlphaAndFirst :=
        stage.conditionalProbabilityGivenAlphaAndFirst
      conditionalExpectationGivenAlpha := stage.C.conditionalExpectationGivenAlpha
      conditionalExpectationGivenAlphaAndFirst :=
        stage.conditionalExpectationGivenAlphaAndFirst
      unconditionalExpectation := stage.C.unconditionalExpectation
      priorityOrdering := stage.C.priorityOrdering
      priorityOrderingLaw := stage.C.priorityOrderingLaw
      boundedFiniteComparison := stage.C.boundedFiniteComparison
      eventFiniteComparison := stage.C.eventFiniteComparison
      event_priority_lt_priority := stage.C.event_priority_lt_priority
      event_priority_eq_priority := stage.C.event_priority_eq_priority
      event_priorityOrdering_eq := stage.C.event_priorityOrdering_eq
      event_priority_lt_const := stage.C.event_priority_lt_const
      event_const_lt_priority := stage.C.event_const_lt_priority
      event_lowerTail := stage.event_lowerTail
      event_compl := stage.C.event_compl
      event_inter := stage.C.event_inter
      event_union := stage.C.event_union
      bounded_const := stage.C.bounded_const
      bounded_indicator := stage.C.bounded_indicator
      bounded_finite_linear_combination := stage.C.bounded_finite_linear_combination
      bounded_finset_edge_set_linear_combination := by
        intro c B hB hEvents
        exact stage.C.bounded_finite_linear_combination
          (ι := Finset (Finset V)) c B hEvents
      conditionalExpectationGivenAlphaAndFirst_finite_linear_combination := by
        intro v t ι hι c B hDec hEvents
        exact
          stage.conditionalExpectationGivenAlphaAndFirst_finite_linear_combination
            v t ι c B hEvents
      unconditionalExpectation_finite_linear_combination := by
        intro ι hι c B hDec hEvents
        exact stage.C.unconditionalExpectation_finite_linear_combination
          ι c B hEvents
      priority_mem_unit_interval := stage.C.priority_mem_unit
      lowerTailProbabilityGivenAlpha := stage.lowerTailProbabilityGivenAlpha
      lowerTailProbabilityGivenAlphaAndFirst :=
        stage.lowerTailProbabilityGivenAlphaAndFirst
      conditionalProbabilityGivenAlphaAndFirst_le_one :=
        stage.conditionalProbabilityGivenAlphaAndFirst_le_one
      conditionalProbabilityGivenAlphaAndFirst_mono_of_imp := by
        intro v t B D hBdec hDdec hB hD hfirstPos himp
        have hprob :
            stage.C.conditionalProbabilityGivenAlpha v t
                (stage.firstnessEvent v t) =
              stage.C.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ matchingEdge v, u ≠ v →
                    stage.C.priority ω u < t) :=
          stage.C.conditionalProbabilityGivenAlpha_fiber_congr v t
            (stage.firstnessEvent v t)
            (fun ω =>
              ∀ u ∈ matchingEdge v, u ≠ v →
                stage.C.priority ω u < t)
            (by
              intro ω hω
              exact stage.firstnessEvent_spec v t ω)
        exact
          stage.conditionalProbabilityGivenAlphaAndFirst_mono_of_imp
            v t B D hB hD (by rwa [hprob]) (by
              intro ω hω hfirst
              exact himp ω hω ((stage.firstnessEvent_spec v t ω).mp hfirst))
      priority_tie_unconditionalExpectation_eq_zero :=
        stage.priority_tie_unconditionalExpectation_eq_zero
      unconditionalExpectation_indicator_nonnegative := by
        intro B hDec hB
        exact stage.C.unconditionalExpectation_indicator_nonnegative B hB
      unconditionalExpectation_indicator_mono := by
        intro B D hBdec hDdec hB hD hImp
        exact stage.C.unconditionalExpectation_indicator_mono B D hB hD hImp
      unconditionalExpectation_congr_of_event_null := by
        intro T hTdec hT hTnull G H hGH
        exact stage.C.unconditionalExpectation_congr_of_event_null
          T hT hTnull G H hGH
      priorityOrdering_respects_strict_priority :=
        stage.priorityOrdering_respects_strict_priority
      orderingExpectation_eq_orderLaw_sum :=
        stage.orderingExpectation_eq_orderLaw_sum
      coordinateDisintegration := stage.coordinateDisintegration
      conditionalExpectationGivenAlpha_fiber_congr :=
        stage.conditionalExpectationGivenAlpha_fiber_congr
      conditionalProbabilityGivenAlpha_fiber_congr :=
        stage.conditionalProbabilityGivenAlpha_fiber_congr
      conditionalProbability_eq_expect_indicator :=
        stage.C.conditionalProbability_eq_indicator_expectation
      conditionalProbabilityAndFirst_eq_expect_indicator :=
        stage.conditionalProbabilityGivenAlphaAndFirst_eq_indicator_matching
      conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq :=
        by
          intro v t S G B hDec hB hfirstPos hpoint
          have hprob :
              stage.C.conditionalProbabilityGivenAlpha v t
                  (stage.firstnessEvent v t) =
                stage.C.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    ∀ u ∈ matchingEdge v, u ≠ v →
                      stage.C.priority ω u < t) :=
            stage.C.conditionalProbabilityGivenAlpha_fiber_congr v t
              (stage.firstnessEvent v t)
              (fun ω =>
                ∀ u ∈ matchingEdge v, u ≠ v →
                  stage.C.priority ω u < t)
              (by
                intro ω hω
                exact stage.firstnessEvent_spec v t ω)
          have hfirstPos' :
              0 <
                stage.C.conditionalProbabilityGivenAlpha v t
                  (stage.firstnessEvent v t) := by
            rwa [hprob]
          exact
            stage.conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq
              v t S G B hB hfirstPos'
              (by
                intro ω hω hfirst
                exact hpoint ω hω ((stage.firstnessEvent_spec v t ω).mp hfirst))
      firstNormalization := stage.firstnessNormalization_matchingEdge
      lowerTailProbabilityGivenAlpha_outside :=
        stage.lowerTailProbabilityGivenAlpha_outside
      lowerTailProbabilityGivenAlphaAndFirst_outside :=
        stage.lowerTailProbabilityGivenAlphaAndFirst_outside }⟩

end EntropyMethodsFormalization
