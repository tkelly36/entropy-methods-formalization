import EntropyMethodsFormalization.LuriaProductCubeUnconditionalExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeConditionalExpectation]
noncomputable def LuriaProductCubeConditionalExpectation {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (G : LuriaProductCube V → ℝ) : ℝ :=
-- BODY
  if ht : 0 ≤ t ∧ t ≤ 1 then
    ∫ ω,
      G ⟨Function.update ω.1 v t, by
        intro a
        by_cases ha : a = v
        · subst ha
          simp [Function.update, ht]
        · simpa [Function.update, ha] using ω.2 a⟩
      ∂(LuriaProductCubeMeasure (V := V))
  else
    0

end EntropyMethodsFormalization
