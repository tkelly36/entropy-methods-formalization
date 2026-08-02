import EntropyMethodsFormalization.LuriaFiniteProductPriorityConcreteStage

universe u v w x

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityLowerTailFirstnessStage]
structure LuriaFiniteProductPriorityLowerTailFirstnessStage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V)
    extends LuriaFiniteProductPriorityConcreteStage.{u, v, w, x} matchingEdge where
-- BODY
  lowerTailProbabilityGivenAlpha :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A → 0 ≤ t → t ≤ 1 →
      C.conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, C.priority ω u < t) =
        t ^ A.card
  lowerTailProbabilityGivenAlphaAndFirst :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A →
      Disjoint A (matchingEdge v) → 0 ≤ t → t ≤ 1 →
        conditionalProbabilityGivenAlphaAndFirst v t
            (fun ω => ∀ u ∈ A, C.priority ω u < t) =
          t ^ A.card
  event_lowerTail :
    ∀ (_v : V) (t : ℝ) (A : Finset V),
      C.eventFiniteComparison (fun ω => ∀ u ∈ A, C.priority ω u < t)
  conditionalProbabilityGivenAlphaAndFirst_le_one :
    ∀ (v : V) (t : ℝ) (B : C.PrioritySample → Prop), [DecidablePred B] →
      C.eventFiniteComparison B →
        conditionalProbabilityGivenAlphaAndFirst v t B ≤ 1
  conditionalProbabilityGivenAlphaAndFirst_mono_of_imp :
    ∀ (v : V) (t : ℝ) (B D : C.PrioritySample → Prop),
      [DecidablePred B] → [DecidablePred D] →
      C.eventFiniteComparison B → C.eventFiniteComparison D →
      0 < C.conditionalProbabilityGivenAlpha v t (firstnessEvent v t) →
      (∀ ω : C.PrioritySample, C.priority ω v = t → firstnessEvent v t ω →
        B ω → D ω) →
        conditionalProbabilityGivenAlphaAndFirst v t B ≤
          conditionalProbabilityGivenAlphaAndFirst v t D
  conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq :
    ∀ (v : V) (t : ℝ) (S : Finset (Finset V))
      (G : C.PrioritySample → ℝ) (B : Finset V → C.PrioritySample → Prop)
      [∀ f, DecidablePred (B f)],
      (∀ f ∈ S, C.eventFiniteComparison (B f)) →
      0 < C.conditionalProbabilityGivenAlpha v t (firstnessEvent v t) →
      (∀ ω : C.PrioritySample, C.priority ω v = t →
        firstnessEvent v t ω →
          G ω =
            S.sum
              (fun f => if B f ω then (1 : ℝ) else 0)) →
        conditionalExpectationGivenAlphaAndFirst v t G =
          S.sum
            (fun f => conditionalProbabilityGivenAlphaAndFirst v t (B f))

end EntropyMethodsFormalization
