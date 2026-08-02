import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaAvailableFiniteComparisonSupport
import EntropyMethodsFormalization.LuriaFiniteProductPriorityCalculus

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableLogFirstSplit]
theorem LuriaAvailableLogFirstSplit {V : Type*} [Fintype V]
    [DecidableEq V] {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    (available : LuriaAvailableEdges H X)
    (calculus : LuriaFiniteProductPriorityCalculus available.matchingEdge) :
    ∀ (v : V) (t : ℝ),
      calculus.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ)) =
        calculus.conditionalProbabilityGivenAlpha v t
            (fun ω => available.firstInMatchingEdge (calculus.priority ω) v) *
          calculus.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ)) +
        (1 -
          calculus.conditionalProbabilityGivenAlpha v t
            (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)) * 0 := by
-- BODY
  classical
  intro v t
  let G : calculus.PrioritySample → ℝ :=
    fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ)
  let productFirst : calculus.PrioritySample → Prop :=
    fun ω => ∀ u ∈ available.matchingEdge v, u ≠ v → calculus.priority ω u < t
  let availableFirst : calculus.PrioritySample → Prop :=
    fun ω => available.firstInMatchingEdge (calculus.priority ω) v
  have hG : calculus.boundedFiniteComparison G := by
    simpa [G] using
      (LuriaAvailableFiniteComparisonSupport available calculus).2.2.2 v
  have hfirst_iff :
      ∀ ω : calculus.PrioritySample, calculus.priority ω v = t →
        (productFirst ω ↔ availableFirst ω) := by
    intro ω hω
    constructor
    · intro hprod
      dsimp [availableFirst]
      rw [available.firstInMatchingEdge_iff]
      intro u hu hne
      simpa [hω] using hprod u hu hne
    · intro havail
      dsimp [productFirst]
      have hlocal :=
        (available.firstInMatchingEdge_iff (calculus.priority ω) v).mp havail
      intro u hu hne
      simpa [hω] using hlocal u hu hne
  have hprob :
      calculus.conditionalProbabilityGivenAlpha v t productFirst =
        calculus.conditionalProbabilityGivenAlpha v t availableFirst := by
    exact calculus.conditionalProbabilityGivenAlpha_fiber_congr
      v t productFirst availableFirst hfirst_iff
  have htruncate :
      calculus.conditionalExpectationGivenAlpha v t G =
        calculus.conditionalExpectationGivenAlpha v t
          (fun ω => if productFirst ω then G ω else 0) := by
    symm
    refine calculus.conditionalExpectationGivenAlpha_fiber_congr
      v t (fun ω => if productFirst ω then G ω else 0) G ?_
    intro ω hω
    by_cases hprod : productFirst ω
    · simp [hprod]
    · have hnot_available : ¬ availableFirst ω := by
        intro havail
        exact hprod ((hfirst_iff ω hω).2 havail)
      have hcount :
          available.availableCount (calculus.priority ω) v = 1 := by
        exact available.availableCount_eq_one_of_not_first
          (calculus.priority ω) v hnot_available
      simp [G, hprod, hcount]
  have hnorm :
      calculus.conditionalExpectationGivenAlpha v t
          (fun ω => if productFirst ω then G ω else 0) =
        calculus.conditionalProbabilityGivenAlpha v t productFirst *
          calculus.conditionalExpectationGivenAlphaAndFirst v t G := by
    simpa [productFirst] using calculus.firstNormalization v t G hG
  calc
    calculus.conditionalExpectationGivenAlpha v t G
        = calculus.conditionalExpectationGivenAlpha v t
            (fun ω => if productFirst ω then G ω else 0) := htruncate
    _ = calculus.conditionalProbabilityGivenAlpha v t productFirst *
          calculus.conditionalExpectationGivenAlphaAndFirst v t G := hnorm
    _ = calculus.conditionalProbabilityGivenAlpha v t availableFirst *
          calculus.conditionalExpectationGivenAlphaAndFirst v t G := by rw [hprob]
    _ = calculus.conditionalProbabilityGivenAlpha v t
            (fun ω => available.firstInMatchingEdge (calculus.priority ω) v) *
          calculus.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => Real.log
              (available.availableCount (calculus.priority ω) v : ℝ)) +
        (1 -
          calculus.conditionalProbabilityGivenAlpha v t
            (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)) * 0 := by
      simp [G, availableFirst]

end EntropyMethodsFormalization
