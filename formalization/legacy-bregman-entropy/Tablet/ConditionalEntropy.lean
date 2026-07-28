import Tablet.FiniteEntropy

-- [TABLET NODE: ConditionalEntropy]
noncomputable def ConditionalEntropy {Ω S T : Type*} [Fintype Ω] [Fintype S]
    [Fintype T] [DecidableEq S] [DecidableEq T] (μ : FiniteProbability Ω)
    (X : Ω → S) (Y : Ω → T) : ℝ :=
-- BODY
  ∑ t, PointProbability μ Y t *
    (-∑ s,
      (if PointProbability μ Y t = 0 then 0
       else
        Finset.sum (Finset.univ.filter (fun ω => X ω = s ∧ Y ω = t)) (fun ω => μ.prob ω) /
          PointProbability μ Y t) *
        Real.log
          (if PointProbability μ Y t = 0 then 0
           else
            Finset.sum (Finset.univ.filter (fun ω => X ω = s ∧ Y ω = t)) (fun ω => μ.prob ω) /
              PointProbability μ Y t))
