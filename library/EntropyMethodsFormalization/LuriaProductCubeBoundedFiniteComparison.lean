import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeBoundedFiniteComparison]
inductive LuriaProductCubeBoundedFiniteComparison {V : Type u}
    [Fintype V] [DecidableEq V] :
    (LuriaProductCube V → ℝ) → Prop where
-- BODY
  | const (c : ℝ) :
      LuriaProductCubeBoundedFiniteComparison (fun _ => c)
  | indicator (B : LuriaProductCube V → Prop) [DecidablePred B] :
      LuriaProductCubeFiniteComparisonEvent B →
        LuriaProductCubeBoundedFiniteComparison
          (fun ω => if B ω then (1 : ℝ) else 0)
  | finite_linear_combination (ι : Type w) [Fintype ι] (c : ι → ℝ)
      (B : ι → LuriaProductCube V → Prop) [∀ i, DecidablePred (B i)] :
      (∀ i, LuriaProductCubeFiniteComparisonEvent (B i)) →
        LuriaProductCubeBoundedFiniteComparison
          (fun ω =>
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0))

end EntropyMethodsFormalization
