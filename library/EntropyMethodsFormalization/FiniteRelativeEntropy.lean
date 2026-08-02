import EntropyMethodsFormalization.AbsolutelyContinuous

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteRelativeEntropy]
noncomputable def FiniteRelativeEntropy {S : Type*} [Fintype S]
    (q p : FiniteProbabilityLaw S) (_h : AbsolutelyContinuous q p) : ℝ :=
-- BODY
  (Finset.univ : Finset S).sum fun s =>
    if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)

end EntropyMethodsFormalization
