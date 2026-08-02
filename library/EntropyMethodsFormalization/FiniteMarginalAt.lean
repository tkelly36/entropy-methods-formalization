import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteMarginalAt]
noncomputable def FiniteMarginalAt {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw ((i : ι) → Ω i)) (i : ι) :
    FiniteProbabilityLaw (Ω i) :=
-- BODY
  FinitePushforward p (fun x => x i)

end EntropyMethodsFormalization
