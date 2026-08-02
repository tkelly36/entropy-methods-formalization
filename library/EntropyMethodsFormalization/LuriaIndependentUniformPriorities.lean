import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaIndependentUniformPriorities]
structure LuriaIndependentUniformPriorities {V Ω : Type*} [Fintype V]
    [DecidableEq V]
    (priority : Ω → V → ℝ)
    (matchingEdge : V → Finset V)
    (conditionalProbabilityGivenAlpha :
      V → ℝ → (Ω → Prop) → ℝ)
    (conditionalProbabilityGivenAlphaAndFirst :
      V → ℝ → (Ω → Prop) → ℝ) where
-- BODY
  priority_mem_unit_interval :
    ∀ (ω : Ω) (v : V), 0 ≤ priority ω v ∧ priority ω v ≤ 1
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

end EntropyMethodsFormalization
