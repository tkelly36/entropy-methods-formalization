import Tablet.FiniteEntropy

-- [TABLET NODE: EntropySupportBound]
lemma EntropySupportBound {Ω S : Type*} [Fintype Ω] [Fintype S] [DecidableEq S]
    (μ : FiniteProbability Ω) (X : Ω → S)
    (hS : 0 < Fintype.card S) :
    FiniteEntropy μ X ≤ Real.log (Fintype.card S) := by
-- BODY
  sorry
