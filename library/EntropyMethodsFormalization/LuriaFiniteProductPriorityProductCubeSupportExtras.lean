import EntropyMethodsFormalization.FiniteProductCubeSupport

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityProductCubeSupportExtras]
structure LuriaFiniteProductPriorityProductCubeSupportExtras {V : Type u}
    [Fintype V] [DecidableEq V]
    (C : FiniteProductCubeSupport.{u, u, w, 0, 0} V) where
-- BODY
  boundedFiniteComparisonNormalForm :
    ∀ (G : C.PrioritySample → ℝ), C.boundedFiniteComparison G →
      ∃ (ι : Type w) (_ : Fintype ι)
        (coeff : ι → ℝ) (events : ι → C.PrioritySample → Prop)
        (decEvents : ∀ i, DecidablePred (events i)),
        (∀ i, C.eventFiniteComparison (events i)) ∧
          ∀ ω : C.PrioritySample,
            G ω =
              letI := decEvents
              (Finset.univ : Finset ι).sum
                (fun i => coeff i * if events i ω then (1 : ℝ) else 0)

end EntropyMethodsFormalization
