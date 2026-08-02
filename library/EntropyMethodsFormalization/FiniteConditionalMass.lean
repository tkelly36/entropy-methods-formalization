import EntropyMethodsFormalization.FiniteMarginalRight

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteConditionalMass]
noncomputable def FiniteConditionalMass {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) (t : T) (s : S) : ℝ :=
-- BODY
  if (FiniteMarginalRight p).mass t = 0 then 0
  else p.mass (s, t) / (FiniteMarginalRight p).mass t

end EntropyMethodsFormalization
