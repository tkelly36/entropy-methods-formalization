import EntropyMethodsFormalization.FiniteProductCubeSupport

universe u v w x

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityConcreteStage]
structure LuriaFiniteProductPriorityConcreteStage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) where
-- BODY
  C : FiniteProductCubeSupport.{u, v, w, 0, 0} V
  conditionalProbabilityGivenAlphaAndFirst :
    V → ℝ → (C.PrioritySample → Prop) → ℝ
  conditionalExpectationGivenAlphaAndFirst :
    V → ℝ → (C.PrioritySample → ℝ) → ℝ
  firstnessEvent : V → ℝ → C.PrioritySample → Prop
  firstnessEvent_spec :
    ∀ (v : V) (t : ℝ) (ω : C.PrioritySample),
      firstnessEvent v t ω ↔
        ∀ u ∈ matchingEdge v, u ≠ v → C.priority ω u < t
  firstnessEvent_decidable :
    ∀ (v : V) (t : ℝ), DecidablePred (firstnessEvent v t)
  conditionalProbabilityGivenAlphaAndFirst_eq_indicator :
    ∀ (v : V) (t : ℝ) (B : C.PrioritySample → Prop), [DecidablePred B] →
      C.eventFiniteComparison B →
        conditionalProbabilityGivenAlphaAndFirst v t B =
          conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => if B ω then (1 : ℝ) else 0)
  firstnessNormalization :
    ∀ (v : V) (t : ℝ) (G : C.PrioritySample → ℝ), C.boundedFiniteComparison G →
      C.conditionalExpectationGivenAlpha v t
          (fun ω =>
            letI := firstnessEvent_decidable v t
            if firstnessEvent v t ω then G ω else 0) =
        C.conditionalProbabilityGivenAlpha v t (firstnessEvent v t) *
          conditionalExpectationGivenAlphaAndFirst v t G
  lowerTailProbabilityGivenAlpha_outside :
    ∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      C.conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, C.priority ω u < t) = 0
  lowerTailProbabilityGivenAlphaAndFirst_outside :
    ∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      conditionalProbabilityGivenAlphaAndFirst v t
          (fun ω => ∀ u ∈ A, C.priority ω u < t) = 0
  boundedFiniteComparisonNormalForm :
    ∀ (G : C.PrioritySample → ℝ), C.boundedFiniteComparison G →
      ∃ (ι : Type x) (_ : Fintype ι)
        (coeff : ι → ℝ) (events : ι → C.PrioritySample → Prop)
        (decEvents : ∀ i, DecidablePred (events i)),
        (∀ i, C.eventFiniteComparison (events i)) ∧
          ∀ ω : C.PrioritySample,
            G ω =
              letI := decEvents
              (Finset.univ : Finset ι).sum
                (fun i => coeff i * if events i ω then (1 : ℝ) else 0)
  conditionalExpectationGivenAlphaAndFirst_finite_linear_combination :
    ∀ (v : V) (t : ℝ) (ι : Type) [Fintype ι] (c : ι → ℝ)
      (B : ι → C.PrioritySample → Prop) [∀ i, DecidablePred (B i)],
      (∀ i, C.eventFiniteComparison (B i)) →
        conditionalExpectationGivenAlphaAndFirst v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                conditionalExpectationGivenAlphaAndFirst v t
                  (fun ω => if B i ω then (1 : ℝ) else 0))
  eventFiniteComparison_firstness :
    ∀ (v : V) (t : ℝ), C.eventFiniteComparison (firstnessEvent v t)

end EntropyMethodsFormalization
