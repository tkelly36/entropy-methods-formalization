import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaAvailableFiniteComparisonSupport
import EntropyMethodsFormalization.LuriaAvailableLogFirstSplit
import EntropyMethodsFormalization.LuriaDirectProductFirstnessProbabilityLaws
import EntropyMethodsFormalization.LuriaFiniteProductPriorityCalculus
import EntropyMethodsFormalization.LuriaFiniteProductPriorityCalculusConstruction
import EntropyMethodsFormalization.LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage
import EntropyMethodsFormalization.LuriaIndependentUniformPriorities
import EntropyMethodsFormalization.LuriaPriorityExperiment
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityNonnegative
import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingPushforward
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingStrictPriority
import EntropyMethodsFormalization.LuriaProductCubePriorityTieExpectationZero

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaPriorityExperimentConstruction]
theorem LuriaPriorityExperimentConstruction {V : Type*} [Fintype V]
    [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k d : ℕ)
    (huniform : HypergraphKUniform H k)
    (hregular : HypergraphDRegular H d)
    (hmatching : HypergraphPerfectMatching H X)
    (available :
      LuriaAvailableEdges H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X})) :
    Nonempty
      { experiment :
        LuriaPriorityExperiment H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          k d huniform hregular available //
        experiment.priorityOrderingLaw = LuriaProductCubePriorityOrderingLaw } := by
-- BODY
  classical
  rcases LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage
      (matchingEdge := available.matchingEdge) with
    ⟨lowerTailStage, hProductCube⟩
  rcases hProductCube with
    ⟨realize, hpriority, huncond, hordering, hlaw,
      hfirstNonneg, hfirstUnivStored, hfirstConcentrationStored⟩
  let orderingStage :
      LuriaFiniteProductPriorityOrderingStage available.matchingEdge := {
    lowerTailStage with
    priority_tie_unconditionalExpectation_eq_zero := by
      intro u v huv
      rw [huncond]
      have hfun :
          (fun α : LuriaProductCube V =>
              if lowerTailStage.C.priority (realize.symm α) u =
                  lowerTailStage.C.priority (realize.symm α) v then (1 : ℝ) else 0) =
            (fun α : LuriaProductCube V =>
              if α.1 u = α.1 v then (1 : ℝ) else 0) := by
        funext α
        rw [hpriority (realize.symm α) u, hpriority (realize.symm α) v]
        simp
      rw [hfun]
      exact LuriaProductCubePriorityTieExpectationZero (V := V) huv
    priorityOrdering_respects_strict_priority := by
      intro ω u v hstrict
      rw [hordering ω]
      apply LuriaProductCubePriorityOrderingStrictPriority
      rwa [← hpriority ω v, ← hpriority ω u]
    orderingExpectation_eq_orderLaw_sum := by
      intro F
      rw [huncond]
      have hfun :
          (fun α : LuriaProductCube V =>
              F (lowerTailStage.C.priorityOrdering (realize.symm α))) =
            (fun α : LuriaProductCube V =>
              F (LuriaProductCubePriorityOrdering α)) := by
        funext α
        rw [hordering (realize.symm α)]
        simp
      rw [hfun, hlaw]
      exact LuriaProductCubePriorityOrderingPushforward (V := V) F
  }
  have hCoordinateDisintegration :
      ∀ (a : V) (G : orderingStage.C.PrioritySample → ℝ),
        orderingStage.C.boundedFiniteComparison G →
          orderingStage.C.unconditionalExpectation G =
            ∫ t in (0 : ℝ)..1,
          orderingStage.C.conditionalExpectationGivenAlpha a t G := by
    intro a G hG
    exact orderingStage.C.coordinateDisintegration a G hG
  have hExpectationFiberCongr :
      ∀ (a : V) (t : ℝ) (G H : orderingStage.C.PrioritySample → ℝ),
        (∀ ω : orderingStage.C.PrioritySample,
          orderingStage.C.priority ω a = t → G ω = H ω) →
          orderingStage.C.conditionalExpectationGivenAlpha a t G =
            orderingStage.C.conditionalExpectationGivenAlpha a t H := by
    exact orderingStage.C.conditionalExpectationGivenAlpha_fiber_congr
  have hProbabilityFiberCongr :
      ∀ (a : V) (t : ℝ) (B D : orderingStage.C.PrioritySample → Prop),
        (∀ ω : orderingStage.C.PrioritySample,
          orderingStage.C.priority ω a = t → (B ω ↔ D ω)) →
          orderingStage.C.conditionalProbabilityGivenAlpha a t B =
            orderingStage.C.conditionalProbabilityGivenAlpha a t D := by
    exact orderingStage.C.conditionalProbabilityGivenAlpha_fiber_congr
  let stage :
      LuriaFiniteProductPriorityDisintegrationStage available.matchingEdge :=
    { orderingStage with
      coordinateDisintegration := hCoordinateDisintegration
      conditionalExpectationGivenAlpha_fiber_congr := hExpectationFiberCongr
      conditionalProbabilityGivenAlpha_fiber_congr := hProbabilityFiberCongr
      firstnessNormalization_matchingEdge := by
        intro a t G hG
        let displayed : orderingStage.C.PrioritySample → Prop :=
          fun ω => ∀ b ∈ available.matchingEdge a, b ≠ a →
            orderingStage.C.priority ω b < t
        let stored : orderingStage.C.PrioritySample → Prop :=
          orderingStage.firstnessEvent a t
        let displayedFun : orderingStage.C.PrioritySample → ℝ :=
          fun ω => if displayed ω then G ω else 0
        let storedFun : orderingStage.C.PrioritySample → ℝ :=
          fun ω =>
            letI := orderingStage.firstnessEvent_decidable a t
            if stored ω then G ω else 0
        have hEvent :
            ∀ ω : orderingStage.C.PrioritySample, stored ω ↔ displayed ω := by
          intro ω
          exact orderingStage.firstnessEvent_spec a t ω
        have hFunFiber :
            ∀ ω : orderingStage.C.PrioritySample,
              orderingStage.C.priority ω a = t →
                displayedFun ω = storedFun ω := by
          intro ω hω
          by_cases hstored : stored ω
          · have hdisplayed : displayed ω := (hEvent ω).mp hstored
            simp [displayedFun, storedFun, hdisplayed, hstored]
          · have hdisplayed : ¬ displayed ω := by
              intro hdisplayed
              exact hstored ((hEvent ω).mpr hdisplayed)
            simp [displayedFun, storedFun, hdisplayed, hstored]
        have hProbFiber :
            ∀ ω : orderingStage.C.PrioritySample,
              orderingStage.C.priority ω a = t →
                (displayed ω ↔ stored ω) := by
          intro ω hω
          exact (hEvent ω).symm
        have hFunEq :
            orderingStage.C.conditionalExpectationGivenAlpha a t displayedFun =
              orderingStage.C.conditionalExpectationGivenAlpha a t storedFun :=
          by
            exact hExpectationFiberCongr a t displayedFun storedFun hFunFiber
        have hProbEq :
            orderingStage.C.conditionalProbabilityGivenAlpha a t displayed =
              orderingStage.C.conditionalProbabilityGivenAlpha a t stored :=
          by
            exact hProbabilityFiberCongr a t displayed stored hProbFiber
        change
          orderingStage.C.conditionalExpectationGivenAlpha a t displayedFun =
            orderingStage.C.conditionalProbabilityGivenAlpha a t displayed *
              orderingStage.conditionalExpectationGivenAlphaAndFirst a t G
        rw [hFunEq, hProbEq]
        exact orderingStage.firstnessNormalization a t G hG
      conditionalProbabilityGivenAlphaAndFirst_eq_indicator_matching := by
        intro a t B hB hfinite
        exact orderingStage.conditionalProbabilityGivenAlphaAndFirst_eq_indicator a t B hfinite }
  have hfirstUniv :
      ∀ (v : V) (t : ℝ),
        0 <
          stage.C.conditionalProbabilityGivenAlpha v t
            (fun ω =>
              ∀ u ∈ available.matchingEdge v, u ≠ v →
                stage.C.priority ω u < t) →
          stage.conditionalProbabilityGivenAlphaAndFirst v t
            (fun _ => True) = 1 := by
    intro v t hpos
    have hstored :
        0 <
          orderingStage.C.conditionalProbabilityGivenAlpha v t
            (orderingStage.firstnessEvent v t) := by
      have hEq :
          orderingStage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  orderingStage.C.priority ω u < t) =
            orderingStage.C.conditionalProbabilityGivenAlpha v t
              (orderingStage.firstnessEvent v t) := by
        apply orderingStage.C.conditionalProbabilityGivenAlpha_fiber_congr
        intro ω hω
        exact (orderingStage.firstnessEvent_spec v t ω).symm
      rwa [hEq] at hpos
    exact hfirstUnivStored v t hstored
  have hfirstConcentration :
      ∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
        [DecidablePred B] → stage.C.eventFiniteComparison B →
          (∀ ω : stage.C.PrioritySample, stage.C.priority ω v = t →
            (B ω ↔
              ∀ u ∈ available.matchingEdge v, u ≠ v →
                stage.C.priority ω u < t)) →
          0 <
            stage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  stage.C.priority ω u < t) →
          stage.conditionalProbabilityGivenAlphaAndFirst v t B = 1 := by
    intro v t B hDec hB hagree hpos
    have hstored_pos :
        0 <
          orderingStage.C.conditionalProbabilityGivenAlpha v t
            (orderingStage.firstnessEvent v t) := by
      have hEq :
          orderingStage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  orderingStage.C.priority ω u < t) =
            orderingStage.C.conditionalProbabilityGivenAlpha v t
              (orderingStage.firstnessEvent v t) := by
        apply orderingStage.C.conditionalProbabilityGivenAlpha_fiber_congr
        intro ω hω
        exact (orderingStage.firstnessEvent_spec v t ω).symm
      rwa [hEq] at hpos
    apply hfirstConcentrationStored v t B hB
    · intro ω hω
      exact (hagree ω hω).trans (orderingStage.firstnessEvent_spec v t ω).symm
    · exact hstored_pos
  let calculus : LuriaFiniteProductPriorityCalculus available.matchingEdge :=
    { PrioritySample := stage.C.PrioritySample
      priority := stage.C.priority
      conditionalProbabilityGivenAlpha := stage.C.conditionalProbabilityGivenAlpha
      conditionalProbabilityGivenAlphaAndFirst :=
        stage.conditionalProbabilityGivenAlphaAndFirst
      conditionalExpectationGivenAlpha := stage.C.conditionalExpectationGivenAlpha
      conditionalExpectationGivenAlphaAndFirst :=
        stage.conditionalExpectationGivenAlphaAndFirst
      unconditionalExpectation := stage.C.unconditionalExpectation
      boundedFiniteComparison := stage.C.boundedFiniteComparison
      priorityOrdering := stage.C.priorityOrdering
      priorityOrderingLaw := stage.C.priorityOrderingLaw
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
                  ∀ u ∈ available.matchingEdge v, u ≠ v →
                    stage.C.priority ω u < t) :=
          stage.C.conditionalProbabilityGivenAlpha_fiber_congr v t
            (stage.firstnessEvent v t)
            (fun ω =>
              ∀ u ∈ available.matchingEdge v, u ≠ v →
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
                    ∀ u ∈ available.matchingEdge v, u ≠ v →
                      stage.C.priority ω u < t) :=
            stage.C.conditionalProbabilityGivenAlpha_fiber_congr v t
              (stage.firstnessEvent v t)
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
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
        stage.lowerTailProbabilityGivenAlphaAndFirst_outside }
  have hSupport := LuriaAvailableFiniteComparisonSupport available calculus
  let SmallCube : Type :=
    { α : Fin (Fintype.card V) → ℝ //
      ∀ i : Fin (Fintype.card V), 0 ≤ α i ∧ α i ≤ 1 }
  let base : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let cubeSmall :
      { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 } ≃ SmallCube :=
    { toFun := fun α =>
        ⟨fun i => α.1 (base.symm i), fun i => α.2 (base.symm i)⟩
      invFun := fun β =>
        ⟨fun a => β.1 (base a), fun a => β.2 (base a)⟩
      left_inv := by
        intro α
        ext a
        simp [base]
      right_inv := by
        intro β
        ext i
        simp [base] }
  let smallEquiv : calculus.PrioritySample ≃ SmallCube :=
    realize.trans cubeSmall
  refine ⟨⟨
    { PrioritySample := ULift SmallCube
      priority := fun ω v => calculus.priority (smallEquiv.symm ω.down) v
      conditionalProbabilityGivenAlpha := fun v t B =>
        calculus.conditionalProbabilityGivenAlpha v t
          (fun ω => B (ULift.up (smallEquiv ω)))
      conditionalProbabilityGivenAlphaAndFirst :=
        fun v t B =>
          calculus.conditionalProbabilityGivenAlphaAndFirst v t
            (fun ω => B (ULift.up (smallEquiv ω)))
      conditionalExpectationGivenAlpha := fun v t G =>
        calculus.conditionalExpectationGivenAlpha v t
          (fun ω => G (ULift.up (smallEquiv ω)))
      conditionalExpectationGivenAlphaAndFirst :=
        fun v t G =>
          calculus.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => G (ULift.up (smallEquiv ω)))
      unconditionalExpectation := fun G =>
        calculus.unconditionalExpectation (fun ω => G (ULift.up (smallEquiv ω)))
      boundedFiniteComparison := fun G =>
        calculus.boundedFiniteComparison (fun ω => G (ULift.up (smallEquiv ω)))
      eventFiniteComparison := fun B =>
        calculus.eventFiniteComparison (fun ω => B (ULift.up (smallEquiv ω)))
      priorityOrdering := fun ω => calculus.priorityOrdering (smallEquiv.symm ω.down)
      priorityOrderingLaw := calculus.priorityOrderingLaw
      conditionalExpectedAvailableCount := fun v t =>
        calculus.conditionalExpectationGivenAlphaAndFirst v t
          (fun ω => (available.availableCount (calculus.priority ω) v : ℝ))
      firstEventProbability := fun v t =>
        calculus.conditionalProbabilityGivenAlpha v t
          (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)
      edgeAvailabilityProbability := fun v t f =>
        calculus.conditionalProbabilityGivenAlphaAndFirst v t
          (fun ω => f ∈ available.availableEdges (calculus.priority ω) v)
      priorities_independent_uniform :=
        { priority_mem_unit_interval := by
            intro ω v
            exact calculus.priority_mem_unit_interval (smallEquiv.symm ω.down) v
          lowerTailProbabilityGivenAlpha := by
            intro v t A hvA ht0 ht1
            simpa [smallEquiv] using
              calculus.lowerTailProbabilityGivenAlpha v t A hvA ht0 ht1
          lowerTailProbabilityGivenAlphaAndFirst :=
            by
              intro v t A hvA hdisj ht0 ht1
              simpa [smallEquiv] using
                calculus.lowerTailProbabilityGivenAlphaAndFirst
                  v t A hvA hdisj ht0 ht1 }
      priority_tie_unconditionalExpectation_eq_zero :=
        by
          intro u v huv
          simpa [smallEquiv] using
            calculus.priority_tie_unconditionalExpectation_eq_zero (u := u) (v := v) huv
      event_priority_eq_priority := by
        intro u v
        simpa [smallEquiv] using calculus.event_priority_eq_priority u v
      event_priorityOrdering_eq := by
        intro ρ
        rcases calculus.event_priorityOrdering_eq ρ with ⟨B, hB, hBiff⟩
        refine ⟨fun ω => B (smallEquiv.symm ω.down), ?_, ?_⟩
        · simpa [smallEquiv] using hB
        · intro ω
          simpa [smallEquiv] using hBiff (smallEquiv.symm ω.down)
      unconditionalExpectation_indicator_nonnegative := by
        intro B hDec hB
        simpa [smallEquiv] using
          calculus.unconditionalExpectation_indicator_nonnegative
            (fun ω => B (ULift.up (smallEquiv ω))) hB
      unconditionalExpectation_indicator_mono := by
        intro B D hBdec hDdec hB hD hImp
        simpa [smallEquiv] using
          calculus.unconditionalExpectation_indicator_mono
            (fun ω => B (ULift.up (smallEquiv ω)))
            (fun ω => D (ULift.up (smallEquiv ω))) hB hD
            (by
              intro ω hBω
              exact hImp (ULift.up (smallEquiv ω)) hBω)
      unconditionalExpectation_congr_of_event_null := by
        intro T hTdec hT hTnull G H hGH
        simpa [smallEquiv] using
          calculus.unconditionalExpectation_congr_of_event_null
            (fun ω => T (ULift.up (smallEquiv ω))) hT
            (by simpa [smallEquiv] using hTnull)
            (fun ω => G (ULift.up (smallEquiv ω)))
            (fun ω => H (ULift.up (smallEquiv ω)))
            (by
              intro ω hTω
              exact hGH (ULift.up (smallEquiv ω)) hTω)
      priorityOrdering_respects_strict_priority := by
        intro ω u v hlt
        exact calculus.priorityOrdering_respects_strict_priority
          (smallEquiv.symm ω.down) hlt
      orderingExpectation_eq_orderLaw_sum := by
        intro F
        simpa [smallEquiv] using calculus.orderingExpectation_eq_orderLaw_sum F
      expectedLogAvailableCount_eq_integral := by
        intro v
        simpa [smallEquiv] using calculus.coordinateDisintegration v
          (fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ))
          (hSupport.2.2.2 v)
      expectedLogAvailableCount_boundedFiniteComparison := by
        intro v
        simpa [smallEquiv] using hSupport.2.2.2 v
      conditionalExpectationGivenAlpha_split_first := by
        intro v t
        simpa [smallEquiv] using LuriaAvailableLogFirstSplit available calculus v t
      conditionalExpectedAvailableCount_eq := by
        intro v t
        simp [smallEquiv]
      firstEventProbability_eq := by
        intro v t
        simp [smallEquiv]
      edgeAvailabilityProbability_eq := by
        intro v t f
        simp [smallEquiv]
      event_edgeAvailability := by
        intro v f
        simpa [smallEquiv] using hSupport.2.1 v f
      event_lowerTail := by
        intro v t A
        simpa [smallEquiv] using calculus.event_lowerTail v t A
      event_compl := by
        intro B hB
        simpa [smallEquiv] using
          calculus.event_compl (fun ω => B (ULift.up (smallEquiv ω))) hB
      event_inter := by
        intro B D hB hD
        simpa [smallEquiv] using
          calculus.event_inter
            (fun ω => B (ULift.up (smallEquiv ω)))
            (fun ω => D (ULift.up (smallEquiv ω))) hB hD
      event_union := by
        intro B D hB hD
        simpa [smallEquiv] using
          calculus.event_union
            (fun ω => B (ULift.up (smallEquiv ω)))
            (fun ω => D (ULift.up (smallEquiv ω))) hB hD
      conditionalExpectationGivenAlphaAndFirst_finite_linear_combination := by
        intro v t ι hι c B hDec hEvents
        simpa [smallEquiv] using
          calculus.conditionalExpectationGivenAlphaAndFirst_finite_linear_combination
            v t ι c (fun i ω => B i (ULift.up (smallEquiv ω))) hEvents
      conditionalProbabilityGivenAlphaAndFirst_eq_expect_indicator := by
        intro v t B hDec hB
        simpa [smallEquiv] using
          calculus.conditionalProbabilityAndFirst_eq_expect_indicator
            v t (fun ω => B (ULift.up (smallEquiv ω))) hB
      conditionalProbabilityGivenAlphaAndFirst_nonnegative := by
        intro v t B hDec hB
        simpa [smallEquiv] using
          hfirstNonneg v t (fun ω => B (ULift.up (smallEquiv ω))) hB
      conditionalProbabilityGivenAlphaAndFirst_univ := by
        intro v t hfirstPos
        have hfirstAvail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  available.firstInMatchingEdge (calculus.priority ω) v) := by
          simpa [smallEquiv] using hfirstPos
        have hfirstTail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ available.matchingEdge v, u ≠ v →
                    calculus.priority ω u < t) := by
          have hprob :
              calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    available.firstInMatchingEdge (calculus.priority ω) v) =
                calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    ∀ u ∈ available.matchingEdge v, u ≠ v →
                      calculus.priority ω u < t) :=
            calculus.conditionalProbabilityGivenAlpha_fiber_congr v t
              (fun ω =>
                available.firstInMatchingEdge (calculus.priority ω) v)
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  calculus.priority ω u < t)
              (by
                intro ω hω
                constructor
                · intro hfirst
                  intro u hu huv
                  have hlt :=
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mp hfirst u hu huv
                  simpa [hω] using hlt
                · intro hfirst
                  exact
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mpr
                    (by
                      intro u hu huv
                      simpa [hω] using hfirst u hu huv))
          rwa [← hprob]
        simpa [smallEquiv] using hfirstUniv v t hfirstTail
      conditionalProbabilityGivenAlphaAndFirst_first := by
        intro v t hfirstPos
        have hfirstAvail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  available.firstInMatchingEdge (calculus.priority ω) v) := by
          simpa [smallEquiv] using hfirstPos
        have hfirstTail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ available.matchingEdge v, u ≠ v →
                    calculus.priority ω u < t) := by
          have hprob :
              calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    available.firstInMatchingEdge (calculus.priority ω) v) =
                calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    ∀ u ∈ available.matchingEdge v, u ≠ v →
                      calculus.priority ω u < t) :=
            calculus.conditionalProbabilityGivenAlpha_fiber_congr v t
              (fun ω =>
                available.firstInMatchingEdge (calculus.priority ω) v)
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  calculus.priority ω u < t)
              (by
                intro ω hω
                constructor
                · intro hfirst
                  intro u hu huv
                  have hlt :=
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mp hfirst u hu huv
                  simpa [hω] using hlt
                · intro hfirst
                  exact
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mpr
                    (by
                      intro u hu huv
                      simpa [hω] using hfirst u hu huv))
          rwa [← hprob]
        simpa [smallEquiv] using
          hfirstConcentration v t
            (fun ω =>
              available.firstInMatchingEdge
                (fun x => calculus.priority (smallEquiv.symm (smallEquiv ω)) x) v)
            (by
              simpa [smallEquiv] using hSupport.1 v)
            (by
              intro ω hω
              constructor
              · intro hfirst
                intro u hu huv
                have hlt :=
                  (available.firstInMatchingEdge_iff
                    (fun x =>
                      calculus.priority (smallEquiv.symm (smallEquiv ω)) x) v).mp
                    hfirst u hu huv
                have hlt' : calculus.priority ω u < t := by
                  simpa [calculus, smallEquiv, hω] using hlt
                simpa using hlt'
              · intro hfirst
                exact
                  (available.firstInMatchingEdge_iff
                    (fun x =>
                      calculus.priority (smallEquiv.symm (smallEquiv ω)) x) v).mpr
                  (by
                    intro u hu huv
                    have hlt : calculus.priority ω u < calculus.priority ω v := by
                      simpa [calculus, smallEquiv, hω] using hfirst u hu huv
                    simpa [smallEquiv] using hlt))
            hfirstTail
      unconditionalExpectation_finite_linear_combination := by
        intro ι hι c B hDec hEvents
        simpa [smallEquiv] using
          calculus.unconditionalExpectation_finite_linear_combination
            ι c (fun i ω => B i (ULift.up (smallEquiv ω))) hEvents
      conditionalProbabilityGivenAlpha_fiber_congr := by
        intro v t B D hiff
        exact calculus.conditionalProbabilityGivenAlpha_fiber_congr v t
          (fun ω => B (ULift.up (smallEquiv ω)))
          (fun ω => D (ULift.up (smallEquiv ω)))
          (by
            intro ω hω
            exact hiff (ULift.up (smallEquiv ω))
              (by simpa [smallEquiv] using hω))
      conditionalProbabilityGivenAlphaAndFirst_le_one := by
        intro v t B hDec hB
        simpa [smallEquiv] using
          calculus.conditionalProbabilityGivenAlphaAndFirst_le_one
            v t (fun ω => B (ULift.up (smallEquiv ω))) hB
      conditionalProbabilityGivenAlphaAndFirst_mono_of_imp := by
        intro v t B D hBdec hDdec hB hD hfirstPos himp
        have hfirstAvail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  available.firstInMatchingEdge (calculus.priority ω) v) := by
          simpa [smallEquiv] using hfirstPos
        have hfirstTail :
            0 <
              calculus.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ available.matchingEdge v, u ≠ v →
                    calculus.priority ω u < t) := by
          have hprob :
              calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    available.firstInMatchingEdge (calculus.priority ω) v) =
                calculus.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    ∀ u ∈ available.matchingEdge v, u ≠ v →
                      calculus.priority ω u < t) :=
            calculus.conditionalProbabilityGivenAlpha_fiber_congr v t
              (fun ω =>
                available.firstInMatchingEdge (calculus.priority ω) v)
              (fun ω =>
                ∀ u ∈ available.matchingEdge v, u ≠ v →
                  calculus.priority ω u < t)
              (by
                intro ω hω
                constructor
                · intro hfirst
                  intro u hu huv
                  have hlt :=
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mp hfirst u hu huv
                  simpa [hω] using hlt
                · intro hfirst
                  exact
                    (available.firstInMatchingEdge_iff
                      (calculus.priority ω) v).mpr
                    (by
                      intro u hu huv
                      simpa [hω] using hfirst u hu huv))
          rwa [← hprob]
        simpa [smallEquiv] using
          calculus.conditionalProbabilityGivenAlphaAndFirst_mono_of_imp
            v t
            (fun ω => B (ULift.up (smallEquiv ω)))
            (fun ω => D (ULift.up (smallEquiv ω))) hB hD hfirstTail
            (by
              intro ω hω hfirst hBω
              have hfirstAvail' :
                  available.firstInMatchingEdge
                    (fun x => calculus.priority (smallEquiv.symm (smallEquiv ω)) x) v := by
                rw [available.firstInMatchingEdge_iff]
                intro u hu huv
                have hlt := hfirst u hu huv
                simpa [smallEquiv, hω] using hlt
              exact himp (ULift.up (smallEquiv ω))
                (by simpa [smallEquiv] using hω) hfirstAvail' hBω)
      conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_first_eq := by
        intro v t S G B hDec hB hfirstPos hpoint
        let B' : Finset V → calculus.PrioritySample → Prop :=
          fun f ω => B f (ULift.up (smallEquiv ω))
        have hB' : ∀ f ∈ S, calculus.eventFiniteComparison (B' f) := hB
        have hpoint' :
            ∀ ω : calculus.PrioritySample, calculus.priority ω v = t →
              (∀ u ∈ available.matchingEdge v, u ≠ v →
                calculus.priority ω u < t) →
                (fun ω => G (ULift.up (smallEquiv ω))) ω =
                  S.sum
                    (fun f => if B' f ω then (1 : ℝ) else 0) := by
          intro ω hω hfirst
          have hfirstAvail :
              available.firstInMatchingEdge
                (fun x => calculus.priority ω x) v := by
            rw [available.firstInMatchingEdge_iff]
            intro u hu huv
            simpa [hω] using hfirst u hu huv
          have hfirstAvail' :
              available.firstInMatchingEdge
                (fun x => calculus.priority (smallEquiv.symm (smallEquiv ω)) x) v := by
            simpa using hfirstAvail
          simpa [B'] using hpoint (ULift.up (smallEquiv ω)) hfirstAvail'
        simpa [B'] using
          calculus.conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq
            v t S (fun ω => G (ULift.up (smallEquiv ω))) B' hB'
            (by
              have hprob :
                  calculus.conditionalProbabilityGivenAlpha v t
                      (fun ω =>
                        available.firstInMatchingEdge
                          (calculus.priority ω) v) =
                    calculus.conditionalProbabilityGivenAlpha v t
                      (fun ω =>
                        ∀ u ∈ available.matchingEdge v, u ≠ v →
                          calculus.priority ω u < t) :=
                calculus.conditionalProbabilityGivenAlpha_fiber_congr v t
                  (fun ω =>
                    available.firstInMatchingEdge
                      (calculus.priority ω) v)
                  (fun ω =>
                    ∀ u ∈ available.matchingEdge v, u ≠ v →
                      calculus.priority ω u < t)
                  (by
                    intro ω hω
                    constructor
                    · intro hfirst
                      intro u hu huv
                      have hlt :=
                        (available.firstInMatchingEdge_iff
                          (calculus.priority ω) v).mp hfirst u hu huv
                      simpa [hω] using hlt
                    · intro hfirst
                      exact
                        (available.firstInMatchingEdge_iff
                          (calculus.priority ω) v).mpr
                          (by
                            intro u hu huv
                            simpa [hω] using hfirst u hu huv))
              have hfirstPosCalc :
                  0 <
                    calculus.conditionalProbabilityGivenAlpha v t
                      (fun ω =>
                        available.firstInMatchingEdge
                          (calculus.priority ω) v) := by
                simpa [smallEquiv] using hfirstPos
              rwa [← hprob])
            hpoint' }, ?_⟩⟩
  exact hlaw

end EntropyMethodsFormalization
