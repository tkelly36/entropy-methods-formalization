import Tablet.FiniteProbability

-- [TABLET NODE: PointProbability]
noncomputable def PointProbability {Ω S : Type*} [Fintype Ω] [Fintype S]
    [DecidableEq S] (μ : FiniteProbability Ω) (X : Ω → S) (s : S) : ℝ :=
-- BODY
  Finset.sum (Finset.univ.filter (fun ω => X ω = s)) (fun ω => μ.prob ω)
