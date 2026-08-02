import EntropyMethodsFormalization.EntropyDefectRelativeEntropy
import EntropyMethodsFormalization.FiniteMutualIndependence
import EntropyMethodsFormalization.RelativeEntropyNonnegative

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropySubadditivity]
theorem EntropySubadditivity {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw ((i : ι) → Ω i)) :
    FiniteEntropy p ≤
      ((Finset.univ : Finset ι).sum fun i => FiniteEntropy (FiniteMarginalAt p i)) ∧
    (FiniteEntropy p =
      ((Finset.univ : Finset ι).sum fun i => FiniteEntropy (FiniteMarginalAt p i)) ↔
      FiniteMutualIndependence p) := by
-- BODY
  classical
  let P : FiniteProbabilityLaw ((i : ι) → Ω i) :=
    FinitePiProductLaw (fun i => FiniteMarginalAt p i)
  let hAC : AbsolutelyContinuous p P := by
    simpa [P] using FiniteJointAbsolutelyContinuousProduct p
  have hdef :
      ((Finset.univ : Finset ι).sum fun i => FiniteEntropy (FiniteMarginalAt p i))
        - FiniteEntropy p =
          FiniteRelativeEntropy p P hAC := by
    simpa [P, hAC] using EntropyDefectRelativeEntropy p
  have hrel := RelativeEntropyNonnegative p P hAC
  constructor
  · have hnonneg :
        0 ≤
          ((Finset.univ : Finset ι).sum fun i => FiniteEntropy (FiniteMarginalAt p i))
            - FiniteEntropy p := by
      rw [hdef]
      exact hrel.1
    linarith
  · constructor
    · intro heq
      have hD0 : FiniteRelativeEntropy p P hAC = 0 := by
        linarith
      have hpoint : ∀ x, p.mass x = P.mass x := hrel.2.mp hD0
      simpa [FiniteMutualIndependence, P] using hpoint
    · intro hind
      have hpoint : ∀ x, p.mass x = P.mass x := by
        simpa [FiniteMutualIndependence, P] using hind
      have hD0 : FiniteRelativeEntropy p P hAC = 0 := hrel.2.mpr hpoint
      linarith

end EntropyMethodsFormalization
