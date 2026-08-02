import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityCalculus]
structure LuriaFiniteProductPriorityCalculus {V : Type*} [Fintype V]
    [DecidableEq V] (matchingEdge : V → Finset V) where
-- BODY
  PrioritySample : Type*
  priority : PrioritySample → V → ℝ
  conditionalProbabilityGivenAlpha :
    V → ℝ → (PrioritySample → Prop) → ℝ
  conditionalProbabilityGivenAlphaAndFirst :
    V → ℝ → (PrioritySample → Prop) → ℝ
  conditionalExpectationGivenAlpha :
    V → ℝ → (PrioritySample → ℝ) → ℝ
  conditionalExpectationGivenAlphaAndFirst :
    V → ℝ → (PrioritySample → ℝ) → ℝ
  unconditionalExpectation : (PrioritySample → ℝ) → ℝ
  priorityOrdering : PrioritySample → (V ≃ Fin (Fintype.card V))
  priorityOrderingLaw : FiniteProbabilityLaw (V ≃ Fin (Fintype.card V))
  boundedFiniteComparison : (PrioritySample → ℝ) → Prop
  eventFiniteComparison : (PrioritySample → Prop) → Prop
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
  event_lowerTail :
    ∀ (_v : V) (t : ℝ) (A : Finset V),
      eventFiniteComparison (fun ω => ∀ u ∈ A, priority ω u < t)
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
  bounded_finset_edge_set_linear_combination :
    ∀ (c : Finset (Finset V) → ℝ)
      (B : Finset (Finset V) → PrioritySample → Prop)
      [∀ S, DecidablePred (B S)],
      (∀ S, eventFiniteComparison (B S)) →
        boundedFiniteComparison
          (fun ω =>
            (Finset.univ : Finset (Finset (Finset V))).sum
              (fun S => c S * if B S ω then (1 : ℝ) else 0))
  conditionalExpectationGivenAlphaAndFirst_finite_linear_combination :
    ∀ (v : V) (t : ℝ) (ι : Type) [Fintype ι] (c : ι → ℝ)
      (B : ι → PrioritySample → Prop) [∀ i, DecidablePred (B i)],
      (∀ i, eventFiniteComparison (B i)) →
        conditionalExpectationGivenAlphaAndFirst v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                conditionalExpectationGivenAlphaAndFirst v t
                  (fun ω => if B i ω then (1 : ℝ) else 0))
  unconditionalExpectation_finite_linear_combination :
    ∀ (ι : Type) [Fintype ι] (c : ι → ℝ) (B : ι → PrioritySample → Prop)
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
  priority_mem_unit_interval :
    ∀ (ω : PrioritySample) (v : V), 0 ≤ priority ω v ∧ priority ω v ≤ 1
  lowerTailProbabilityGivenAlpha :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A → 0 ≤ t → t ≤ 1 →
      conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, priority ω u < t) =
        t ^ A.card
  lowerTailProbabilityGivenAlphaAndFirst :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A →
      Disjoint A (matchingEdge v) → 0 ≤ t → t ≤ 1 →
        conditionalProbabilityGivenAlphaAndFirst v t
            (fun ω => ∀ u ∈ A, priority ω u < t) =
          t ^ A.card
  conditionalProbabilityGivenAlphaAndFirst_le_one :
    ∀ (v : V) (t : ℝ) (B : PrioritySample → Prop), [DecidablePred B] →
      eventFiniteComparison B →
        conditionalProbabilityGivenAlphaAndFirst v t B ≤ 1
  conditionalProbabilityGivenAlphaAndFirst_mono_of_imp :
    ∀ (v : V) (t : ℝ) (B D : PrioritySample → Prop),
      [DecidablePred B] → [DecidablePred D] →
      eventFiniteComparison B → eventFiniteComparison D →
      0 <
        conditionalProbabilityGivenAlpha v t
          (fun ω =>
            ∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t) →
      (∀ ω : PrioritySample, priority ω v = t →
        (∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t) →
          B ω → D ω) →
        conditionalProbabilityGivenAlphaAndFirst v t B ≤
          conditionalProbabilityGivenAlphaAndFirst v t D
  priority_tie_unconditionalExpectation_eq_zero :
    ∀ {u v : V}, u ≠ v →
      unconditionalExpectation
        (fun ω => if priority ω u = priority ω v then (1 : ℝ) else 0) = 0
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
  priorityOrdering_respects_strict_priority :
    ∀ (ω : PrioritySample) {u v : V},
      priority ω v < priority ω u →
        ((priorityOrdering ω) u).val < ((priorityOrdering ω) v).val
  orderingExpectation_eq_orderLaw_sum :
    ∀ F : (V ≃ Fin (Fintype.card V)) → ℝ,
      unconditionalExpectation (fun ω => F (priorityOrdering ω)) =
        (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
          (fun ρ => priorityOrderingLaw.mass ρ * F ρ)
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
  conditionalProbability_eq_expect_indicator :
    ∀ (v : V) (t : ℝ) (B : PrioritySample → Prop), [DecidablePred B] →
      eventFiniteComparison B →
      conditionalProbabilityGivenAlpha v t B =
        conditionalExpectationGivenAlpha v t
          (fun ω => if B ω then (1 : ℝ) else 0)
  conditionalProbabilityAndFirst_eq_expect_indicator :
    ∀ (v : V) (t : ℝ) (B : PrioritySample → Prop), [DecidablePred B] →
      eventFiniteComparison B →
      conditionalProbabilityGivenAlphaAndFirst v t B =
        conditionalExpectationGivenAlphaAndFirst v t
          (fun ω => if B ω then (1 : ℝ) else 0)
  conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq :
    ∀ (v : V) (t : ℝ) (S : Finset (Finset V))
      (G : PrioritySample → ℝ) (B : Finset V → PrioritySample → Prop)
      [∀ f, DecidablePred (B f)],
      (∀ f ∈ S, eventFiniteComparison (B f)) →
      0 <
        conditionalProbabilityGivenAlpha v t
          (fun ω =>
            ∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t) →
      (∀ ω : PrioritySample, priority ω v = t →
        (∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t) →
          G ω =
            S.sum
              (fun f => if B f ω then (1 : ℝ) else 0)) →
        conditionalExpectationGivenAlphaAndFirst v t G =
          S.sum
            (fun f => conditionalProbabilityGivenAlphaAndFirst v t (B f))
  firstNormalization :
    ∀ (v : V) (t : ℝ) (G : PrioritySample → ℝ), boundedFiniteComparison G →
      conditionalExpectationGivenAlpha v t
          (fun ω =>
            if (∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t)
            then G ω else 0) =
        conditionalProbabilityGivenAlpha v t
            (fun ω =>
              ∀ u ∈ matchingEdge v, u ≠ v → priority ω u < t) *
          conditionalExpectationGivenAlphaAndFirst v t G
  lowerTailProbabilityGivenAlpha_outside :
    ∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      conditionalProbabilityGivenAlpha v t
          (fun ω => ∀ u ∈ A, priority ω u < t) = 0
  lowerTailProbabilityGivenAlphaAndFirst_outside :
    ∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      conditionalProbabilityGivenAlphaAndFirst v t
          (fun ω => ∀ u ∈ A, priority ω u < t) = 0

end EntropyMethodsFormalization
