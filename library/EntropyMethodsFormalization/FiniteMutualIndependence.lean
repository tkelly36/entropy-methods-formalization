import EntropyMethodsFormalization.FiniteMarginalAt
import EntropyMethodsFormalization.FinitePiProductLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteMutualIndependence]
def FiniteMutualIndependence {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw ((i : ι) → Ω i)) : Prop :=
-- BODY
  ∀ x, p.mass x =
    (FinitePiProductLaw (fun i => FiniteMarginalAt p i)).mass x

end EntropyMethodsFormalization
