import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteProbabilityLaw]
structure FiniteProbabilityLaw (S : Type*) [Fintype S] where
-- BODY
  mass : S → ℝ
  nonneg : ∀ s, 0 ≤ mass s
  total : (Finset.univ : Finset S).sum mass = 1

end EntropyMethodsFormalization
