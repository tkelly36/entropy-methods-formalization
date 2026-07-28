import Tablet.FiniteEntropy

-- [TABLET NODE: UniformEntropy]
lemma UniformEntropy {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
    (μ : FiniteProbability Ω) (X : Ω → S)
    (hS : 0 < Fintype.card S)
    (h_uniform : ∀ s : S, PointProbability μ X s = ((Fintype.card S : ℝ)⁻¹)) :
    FiniteEntropy μ X = Real.log (Fintype.card S) := by
-- BODY
  sorry
