import EntropyMethodsFormalization.FiniteConditionalMass

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteConditionalEntropy]
noncomputable def FiniteConditionalEntropy {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) : ℝ :=
-- BODY
  (Finset.univ : Finset T).sum fun t =>
    (FiniteMarginalRight p).mass t *
      (-(Finset.univ : Finset S).sum fun s =>
        let c := FiniteConditionalMass p t s
        if c = 0 then 0 else c * Real.log c)

end EntropyMethodsFormalization
