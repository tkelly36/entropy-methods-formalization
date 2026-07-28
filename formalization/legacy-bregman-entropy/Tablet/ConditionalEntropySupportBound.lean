import Tablet.ConditionalEntropy
import Tablet.EntropySupportBound

-- [TABLET NODE: ConditionalEntropySupportBound]
lemma ConditionalEntropySupportBound {Ω S T : Type*} [Fintype Ω] [Fintype S]
    [Fintype T] [DecidableEq S] [DecidableEq T]
    (μ : FiniteProbability Ω) (X : Ω → S) (Y : Ω → T) (m : T → ℕ)
    (hm_pos : ∀ t, 0 < m t)
    (hm_support :
      ∀ t, Fintype.card {s : S //
        ∃ ω : Ω, X ω = s ∧ Y ω = t ∧ μ.prob ω ≠ 0} ≤ m t) :
    ConditionalEntropy μ X Y ≤ ∑ t, PointProbability μ Y t * Real.log (m t) := by
-- BODY
  sorry
