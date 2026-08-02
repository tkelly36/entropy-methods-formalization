import EntropyMethodsFormalization.LuriaProductCubeConditionalExpectation

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeConditionalProbability]
noncomputable def LuriaProductCubeConditionalProbability {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (B : LuriaProductCube V → Prop) : ℝ :=
-- BODY
  by
    classical
    exact LuriaProductCubeConditionalExpectation v t
      (fun ω => if B ω then (1 : ℝ) else 0)

end EntropyMethodsFormalization
