import Tablet.Preamble

-- [TABLET NODE: FiniteProbability]
structure FiniteProbability (Ω : Type*) [Fintype Ω] where
-- BODY
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  total : (∑ ω, prob ω) = 1
