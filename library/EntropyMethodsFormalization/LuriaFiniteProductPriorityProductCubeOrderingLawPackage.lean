import EntropyMethodsFormalization.LuriaFiniteProductPriorityOrderingStage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage
import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingPushforward
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingStrictPriority
import EntropyMethodsFormalization.LuriaProductCubePriorityTieExpectationZero
import EntropyMethodsFormalization.LuriaProductCubeUnconditionalExpectation

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityProductCubeOrderingLawPackage]
theorem LuriaFiniteProductPriorityProductCubeOrderingLawPackage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty
      { stage : LuriaFiniteProductPriorityOrderingStage.{u, u, w, w}
          matchingEdge //
        ∃ realize :
          stage.C.PrioritySample ≃
            { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 },
          (∀ (ω : stage.C.PrioritySample) (a : V),
            stage.C.priority ω a = (realize ω).1 a) ∧
          (∀ G : stage.C.PrioritySample → ℝ,
            stage.C.unconditionalExpectation G =
              LuriaProductCubeUnconditionalExpectation
                (fun α : LuriaProductCube V => G (realize.symm α))) ∧
          (∀ ω : stage.C.PrioritySample,
            stage.C.priorityOrdering ω =
              LuriaProductCubePriorityOrdering (realize ω)) ∧
          stage.C.priorityOrderingLaw = LuriaProductCubePriorityOrderingLaw } := by
-- BODY
  classical
  rcases LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage
      (V := V) (matchingEdge := matchingEdge) with
    ⟨⟨stage, hstage⟩⟩
  rcases hstage with
    ⟨realize, hpriority, huncond, hordering, hlaw, _hfirst_nonnegative,
      _hfirst_univ, _hfirst_concentration⟩
  let orderingStage :
      LuriaFiniteProductPriorityOrderingStage.{u, u, w, w} matchingEdge := {
    stage with
    priority_tie_unconditionalExpectation_eq_zero := by
      intro u v huv
      rw [huncond]
      have hfun :
          (fun α : LuriaProductCube V =>
              if stage.C.priority (realize.symm α) u =
                  stage.C.priority (realize.symm α) v then (1 : ℝ) else 0) =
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
              F (stage.C.priorityOrdering (realize.symm α))) =
            (fun α : LuriaProductCube V =>
              F (LuriaProductCubePriorityOrdering α)) := by
        funext α
        rw [hordering (realize.symm α)]
        simp
      rw [hfun, hlaw]
      exact LuriaProductCubePriorityOrderingPushforward (V := V) F
  }
  refine ⟨⟨orderingStage, ?_⟩⟩
  refine ⟨realize, ?_, ?_, ?_, ?_⟩
  · intro ω a
    exact hpriority ω a
  · intro G
    exact huncond G
  · intro ω
    exact hordering ω
  · exact hlaw

end EntropyMethodsFormalization
