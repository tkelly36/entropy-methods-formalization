import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteProductCubeSupport]
structure FiniteProductCubeSupport (V : Type*) [Fintype V] [DecidableEq V] where
-- BODY
  PrioritySample : Type*
  [measurableSpace : MeasurableSpace PrioritySample]
  measure : MeasureTheory.Measure PrioritySample
  priority : PrioritySample → V → ℝ
  unconditionalExpectation : (PrioritySample → ℝ) → ℝ
  conditionalExpectationGivenAlpha : V → ℝ → (PrioritySample → ℝ) → ℝ
  conditionalProbabilityGivenAlpha : V → ℝ → (PrioritySample → Prop) → ℝ
  boundedFiniteComparison : (PrioritySample → ℝ) → Prop
  eventFiniteComparison : (PrioritySample → Prop) → Prop
  priorityOrdering : PrioritySample → (V ≃ Fin (Fintype.card V))
  priorityOrderingLaw : FiniteProbabilityLaw (V ≃ Fin (Fintype.card V))
  event_priority_lt_priority :
    ∀ u w : V, eventFiniteComparison (fun ω => priority ω u < priority ω w)
  event_priority_eq_priority :
    ∀ u w : V, eventFiniteComparison (fun ω => priority ω u = priority ω w)
  event_priorityOrdering_eq :
    ∀ ρ : V ≃ Fin (Fintype.card V),
      ∃ B : PrioritySample → Prop,
        eventFiniteComparison B ∧
          ∀ ω : PrioritySample, (B ω ↔ priorityOrdering ω = ρ)
  event_priority_lt_const :
    ∀ (u : V) (c : ℝ), eventFiniteComparison (fun ω => priority ω u < c)
  event_const_lt_priority :
    ∀ (u : V) (c : ℝ), eventFiniteComparison (fun ω => c < priority ω u)
  event_compl :
    ∀ B : PrioritySample → Prop, eventFiniteComparison B →
      eventFiniteComparison (fun ω => ¬ B ω)
  event_inter :
    ∀ B D : PrioritySample → Prop, eventFiniteComparison B →
      eventFiniteComparison D → eventFiniteComparison (fun ω => B ω ∧ D ω)
  event_union :
    ∀ B D : PrioritySample → Prop, eventFiniteComparison B →
      eventFiniteComparison D → eventFiniteComparison (fun ω => B ω ∨ D ω)
  bounded_const :
    ∀ c : ℝ, boundedFiniteComparison (fun _ => c)
  bounded_indicator :
    ∀ (B : PrioritySample → Prop) [DecidablePred B], eventFiniteComparison B →
      boundedFiniteComparison (fun ω => if B ω then (1 : ℝ) else 0)
  bounded_finite_linear_combination :
    ∀ (ι : Type*) [Fintype ι] (c : ι → ℝ) (B : ι → PrioritySample → Prop)
      [∀ i, DecidablePred (B i)],
      (∀ i, eventFiniteComparison (B i)) →
        boundedFiniteComparison
          (fun ω =>
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0))
  priority_mem_unit :
    ∀ (ω : PrioritySample) (v : V), 0 ≤ priority ω v ∧ priority ω v ≤ 1
  measure_univ : measure Set.univ = 1
  boundedFiniteComparison_integrable :
    ∀ G : PrioritySample → ℝ, boundedFiniteComparison G →
      @MeasureTheory.Integrable ℝ _ _ PrioritySample measurableSpace G measure
  eventFiniteComparison_measurable :
    ∀ B : PrioritySample → Prop, eventFiniteComparison B →
      @MeasurableSet PrioritySample measurableSpace {ω : PrioritySample | B ω}
  conditionalProbability_eq_indicator_expectation :
    ∀ (v : V) (t : ℝ) (B : PrioritySample → Prop) [DecidablePred B],
      eventFiniteComparison B →
        conditionalProbabilityGivenAlpha v t B =
          conditionalExpectationGivenAlpha v t
            (fun ω => if B ω then (1 : ℝ) else 0)
  unconditionalExpectation_const_one :
    unconditionalExpectation (fun _ => (1 : ℝ)) = 1
  conditionalExpectationGivenAlpha_const_one :
    ∀ (v : V) (t : ℝ), 0 ≤ t → t ≤ 1 →
      conditionalExpectationGivenAlpha v t (fun _ => (1 : ℝ)) = 1
  conditionalProbabilityGivenAlpha_univ :
    ∀ (v : V) (t : ℝ), 0 ≤ t → t ≤ 1 →
      conditionalProbabilityGivenAlpha v t (fun _ => True) = 1
  conditionalProbabilityGivenAlpha_nonnegative :
    ∀ (v : V) (t : ℝ) (B : PrioritySample → Prop), [DecidablePred B] →
      eventFiniteComparison B →
        0 ≤ conditionalProbabilityGivenAlpha v t B
  coordinateLowerTailProbabilityGivenAlpha :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A → 0 ≤ t → t ≤ 1 →
      conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, priority ω u < t) =
        t ^ A.card
  coordinateLowerTailProbabilityGivenAlpha_outside :
    ∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, priority ω u < t) = 0
  unconditionalExpectation_finite_linear_combination :
    ∀ (ι : Type*) [Fintype ι] (c : ι → ℝ) (B : ι → PrioritySample → Prop)
      [∀ i, DecidablePred (B i)],
      (∀ i, eventFiniteComparison (B i)) →
        unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                unconditionalExpectation
                  (fun ω => if B i ω then (1 : ℝ) else 0))
  unconditionalExpectation_indicator_nonnegative :
    ∀ (B : PrioritySample → Prop) [DecidablePred B],
      eventFiniteComparison B →
        0 ≤ unconditionalExpectation
          (fun ω => if B ω then (1 : ℝ) else 0)
  unconditionalExpectation_indicator_mono :
    ∀ (B D : PrioritySample → Prop), [DecidablePred B] →
      [DecidablePred D] → eventFiniteComparison B →
      eventFiniteComparison D → (∀ ω : PrioritySample, B ω → D ω) →
        unconditionalExpectation
          (fun ω => if B ω then (1 : ℝ) else 0) ≤
        unconditionalExpectation
          (fun ω => if D ω then (1 : ℝ) else 0)
  unconditionalExpectation_congr_of_event_null :
    ∀ (T : PrioritySample → Prop) [DecidablePred T],
      eventFiniteComparison T →
      unconditionalExpectation
          (fun ω => if T ω then (1 : ℝ) else 0) = 0 →
      ∀ G H : PrioritySample → ℝ,
        (∀ ω : PrioritySample, ¬ T ω → G ω = H ω) →
          unconditionalExpectation G = unconditionalExpectation H
  conditionalExpectation_finite_linear_combination :
    ∀ (v : V) (t : ℝ) (ι : Type*) [Fintype ι] (c : ι → ℝ)
      (B : ι → PrioritySample → Prop) [∀ i, DecidablePred (B i)],
      (∀ i, eventFiniteComparison (B i)) →
        conditionalExpectationGivenAlpha v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                conditionalExpectationGivenAlpha v t
                  (fun ω => if B i ω then (1 : ℝ) else 0))
  coordinateDisintegration :
    ∀ (v : V) (G : PrioritySample → ℝ), boundedFiniteComparison G →
      unconditionalExpectation G =
        ∫ t in (0 : ℝ)..1, conditionalExpectationGivenAlpha v t G
  conditionalExpectationGivenAlpha_fiber_congr :
    ∀ (v : V) (t : ℝ) (G H : PrioritySample → ℝ),
      (∀ ω : PrioritySample, priority ω v = t → G ω = H ω) →
        conditionalExpectationGivenAlpha v t G =
          conditionalExpectationGivenAlpha v t H
  conditionalProbabilityGivenAlpha_fiber_congr :
    ∀ (v : V) (t : ℝ) (B D : PrioritySample → Prop),
      (∀ ω : PrioritySample, priority ω v = t → (B ω ↔ D ω)) →
        conditionalProbabilityGivenAlpha v t B =
          conditionalProbabilityGivenAlpha v t D

end EntropyMethodsFormalization
