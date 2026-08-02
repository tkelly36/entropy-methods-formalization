import EntropyMethodsFormalization.FiniteProductCubeSupport
import EntropyMethodsFormalization.LuriaFiniteProductPriorityConcreteStage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityDisintegrationStage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeOrderingLawPackage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage
import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingPushforward
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingStrictPriority
import EntropyMethodsFormalization.LuriaProductCubePriorityTieExpectationZero

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction]
theorem LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty
      { stage : LuriaFiniteProductPriorityDisintegrationStage.{u, u, w, w} matchingEdge //
        ∃ realize :
          stage.C.PrioritySample ≃
            { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 },
          (∀ (ω : stage.C.PrioritySample) (a : V),
            stage.C.priority ω a = (realize ω).1 a) ∧
          (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
            [DecidablePred B] → stage.C.eventFiniteComparison B →
              0 ≤ stage.conditionalProbabilityGivenAlphaAndFirst v t B) ∧
          (∀ (v : V) (t : ℝ),
            0 <
              stage.C.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t) →
              stage.conditionalProbabilityGivenAlphaAndFirst v t
                (fun _ => True) = 1) ∧
          (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
            [DecidablePred B] → stage.C.eventFiniteComparison B →
              (∀ ω : stage.C.PrioritySample, stage.C.priority ω v = t →
                (B ω ↔
                  ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t)) →
              0 <
                stage.C.conditionalProbabilityGivenAlpha v t
                  (fun ω =>
                    ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t) →
              stage.conditionalProbabilityGivenAlphaAndFirst v t B = 1) } := by
-- BODY
  classical
  rcases LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage.{u, w}
      matchingEdge with
    ⟨lowerTailStage, hProductCube⟩
  rcases hProductCube with
    ⟨realize, hpriority, huncond, hordering, hlaw,
      hfirst_nonnegative, hfirst_univ, hfirst_concentration⟩
  let orderingStage :
      LuriaFiniteProductPriorityOrderingStage.{u, u, w, w} matchingEdge := {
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
  let disintegrationStage :
      LuriaFiniteProductPriorityDisintegrationStage.{u, u, w, w} matchingEdge :=
    { orderingStage with
      coordinateDisintegration := hCoordinateDisintegration
      conditionalExpectationGivenAlpha_fiber_congr := hExpectationFiberCongr
      conditionalProbabilityGivenAlpha_fiber_congr := hProbabilityFiberCongr
      firstnessNormalization_matchingEdge := by
        intro a t G hG
        let displayed : orderingStage.C.PrioritySample → Prop :=
          fun ω => ∀ b ∈ matchingEdge a, b ≠ a → orderingStage.C.priority ω b < t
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
  refine ⟨disintegrationStage, ⟨realize, ?_, ?_, ?_, ?_⟩⟩
  · exact hpriority
  · intro v t B hDec hB
    exact hfirst_nonnegative v t B hB
  · intro v t hpos
    have hstored :
        0 <
          orderingStage.C.conditionalProbabilityGivenAlpha v t
            (orderingStage.firstnessEvent v t) := by
      have hEq :
          orderingStage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ matchingEdge v, u ≠ v →
                  orderingStage.C.priority ω u < t) =
            orderingStage.C.conditionalProbabilityGivenAlpha v t
              (orderingStage.firstnessEvent v t) := by
        apply orderingStage.C.conditionalProbabilityGivenAlpha_fiber_congr
        intro ω hω
        exact (orderingStage.firstnessEvent_spec v t ω).symm
      rwa [hEq] at hpos
    exact hfirst_univ v t hstored
  · intro v t B hDec hB hagree hpos
    have hstored_pos :
        0 <
          orderingStage.C.conditionalProbabilityGivenAlpha v t
            (orderingStage.firstnessEvent v t) := by
      have hEq :
          orderingStage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ matchingEdge v, u ≠ v →
                  orderingStage.C.priority ω u < t) =
            orderingStage.C.conditionalProbabilityGivenAlpha v t
              (orderingStage.firstnessEvent v t) := by
        apply orderingStage.C.conditionalProbabilityGivenAlpha_fiber_congr
        intro ω hω
        exact (orderingStage.firstnessEvent_spec v t ω).symm
      rwa [hEq] at hpos
    apply hfirst_concentration v t B hB
    · intro ω hω
      exact (hagree ω hω).trans (orderingStage.firstnessEvent_spec v t ω).symm
    · exact hstored_pos

end EntropyMethodsFormalization
