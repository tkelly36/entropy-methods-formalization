import Tablet.PointProbability

-- [TABLET NODE: FiniteEntropy]
noncomputable def FiniteEntropy {Ω S : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] (μ : FiniteProbability Ω) (X : Ω → S) : ℝ :=
-- BODY
  -∑ s, PointProbability μ X s * Real.log (PointProbability μ X s)
