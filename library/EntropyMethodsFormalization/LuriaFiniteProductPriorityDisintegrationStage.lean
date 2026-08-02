import EntropyMethodsFormalization.LuriaFiniteProductPriorityOrderingStage

universe u v w x

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityDisintegrationStage]
structure LuriaFiniteProductPriorityDisintegrationStage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V)
    extends LuriaFiniteProductPriorityOrderingStage.{u, v, w, x} matchingEdge where
-- BODY
  coordinateDisintegration :
    ∀ (v : V) (G : C.PrioritySample → ℝ), C.boundedFiniteComparison G →
      C.unconditionalExpectation G =
        ∫ t in (0 : ℝ)..1, C.conditionalExpectationGivenAlpha v t G
  conditionalExpectationGivenAlpha_fiber_congr :
    ∀ (v : V) (t : ℝ) (G H : C.PrioritySample → ℝ),
      (∀ ω : C.PrioritySample, C.priority ω v = t → G ω = H ω) →
        C.conditionalExpectationGivenAlpha v t G =
          C.conditionalExpectationGivenAlpha v t H
  conditionalProbabilityGivenAlpha_fiber_congr :
    ∀ (v : V) (t : ℝ) (B D : C.PrioritySample → Prop),
      (∀ ω : C.PrioritySample, C.priority ω v = t → (B ω ↔ D ω)) →
        C.conditionalProbabilityGivenAlpha v t B =
          C.conditionalProbabilityGivenAlpha v t D
  firstnessNormalization_matchingEdge :
    ∀ (v : V) (t : ℝ) (G : C.PrioritySample → ℝ), C.boundedFiniteComparison G →
      C.conditionalExpectationGivenAlpha v t
          (fun ω =>
            if (∀ u ∈ matchingEdge v, u ≠ v → C.priority ω u < t)
            then G ω else 0) =
        C.conditionalProbabilityGivenAlpha v t
            (fun ω =>
              ∀ u ∈ matchingEdge v, u ≠ v → C.priority ω u < t) *
          conditionalExpectationGivenAlphaAndFirst v t G
  conditionalProbabilityGivenAlphaAndFirst_eq_indicator_matching :
    ∀ (v : V) (t : ℝ) (B : C.PrioritySample → Prop), [DecidablePred B] →
      C.eventFiniteComparison B →
        conditionalProbabilityGivenAlphaAndFirst v t B =
          conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => if B ω then (1 : ℝ) else 0)

end EntropyMethodsFormalization
