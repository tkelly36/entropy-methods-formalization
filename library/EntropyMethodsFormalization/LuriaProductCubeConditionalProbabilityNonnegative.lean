import EntropyMethodsFormalization.LuriaProductCubeConditionalExpectation
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability

universe u

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeConditionalProbabilityNonnegative]
theorem LuriaProductCubeConditionalProbabilityNonnegative {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (B : LuriaProductCube V → Prop) [DecidablePred B] :
    0 ≤ LuriaProductCubeConditionalProbability v t B := by
-- BODY
  classical
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · rw [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation]
    simp only [ht]
    exact integral_nonneg (fun ω => by
      by_cases h :
          B ⟨Function.update ω.1 v t, by
            intro a
            by_cases ha : a = v
            · subst ha
              simp [Function.update, ht]
            · simpa [Function.update, ha] using ω.2 a⟩ <;> simp [h])
  · simp [LuriaProductCubeConditionalProbability,
      LuriaProductCubeConditionalExpectation, ht]

end EntropyMethodsFormalization
