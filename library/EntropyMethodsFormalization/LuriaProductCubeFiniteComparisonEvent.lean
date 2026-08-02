import EntropyMethodsFormalization.LuriaProductCube

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeFiniteComparisonEvent]
inductive LuriaProductCubeFiniteComparisonEvent {V : Type u}
    [Fintype V] [DecidableEq V] :
    (LuriaProductCube V → Prop) → Prop where
-- BODY
  | whole :
      LuriaProductCubeFiniteComparisonEvent (fun _ => True)
  | priority_lt_priority (u v : V) :
      LuriaProductCubeFiniteComparisonEvent (fun ω => ω.1 u < ω.1 v)
  | priority_eq_priority (u v : V) :
      LuriaProductCubeFiniteComparisonEvent (fun ω => ω.1 u = ω.1 v)
  | priority_lt_const (u : V) (c : ℝ) :
      LuriaProductCubeFiniteComparisonEvent (fun ω => ω.1 u < c)
  | const_lt_priority (u : V) (c : ℝ) :
      LuriaProductCubeFiniteComparisonEvent (fun ω => c < ω.1 u)
  | compl (B : LuriaProductCube V → Prop) :
      LuriaProductCubeFiniteComparisonEvent B →
        LuriaProductCubeFiniteComparisonEvent (fun ω => ¬ B ω)
  | inter (B D : LuriaProductCube V → Prop) :
      LuriaProductCubeFiniteComparisonEvent B →
        LuriaProductCubeFiniteComparisonEvent D →
          LuriaProductCubeFiniteComparisonEvent (fun ω => B ω ∧ D ω)
  | union (B D : LuriaProductCube V → Prop) :
      LuriaProductCubeFiniteComparisonEvent B →
        LuriaProductCubeFiniteComparisonEvent D →
          LuriaProductCubeFiniteComparisonEvent (fun ω => B ω ∨ D ω)

end EntropyMethodsFormalization
