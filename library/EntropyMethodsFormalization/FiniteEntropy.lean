import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteEntropy]
noncomputable def FiniteEntropy {S : Type*} [Fintype S]
    (p : FiniteProbabilityLaw S) : ℝ :=
-- BODY
  (Finset.univ : Finset S).sum fun s =>
    if p.mass s = 0 then 0 else -p.mass s * Real.log (p.mass s)

end EntropyMethodsFormalization
