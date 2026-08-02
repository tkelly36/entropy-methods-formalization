import EntropyMethodsFormalization.FiniteConditionalMass

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteConditionalMutualIndependence]
def FiniteConditionalMutualIndependence {ι Y : Type*} [Fintype ι] [Fintype Y]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw (((i : ι) → Ω i) × Y)) : Prop :=
-- BODY
  ∀ y, (FiniteMarginalRight p).mass y ≠ 0 →
    ∀ x, FiniteConditionalMass p y x =
      ((Finset.univ : Finset ι).prod fun i =>
        FiniteConditionalMass (FinitePushforward p (fun z => (z.1 i, z.2))) y (x i))

end EntropyMethodsFormalization
