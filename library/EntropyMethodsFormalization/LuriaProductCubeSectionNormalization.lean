import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent
import EntropyMethodsFormalization.LuriaProductCubeMeasureNormalization

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeSectionNormalization]
theorem LuriaProductCubeSectionNormalization {V : Type u} [Fintype V]
    [DecidableEq V] :
    (∀ (v : V) (t : ℝ) (B : LuriaProductCube V → Prop) [DecidablePred B],
      LuriaProductCubeFiniteComparisonEvent B →
        LuriaProductCubeConditionalProbability v t B =
          LuriaProductCubeConditionalExpectation v t
            (fun ω => if B ω then (1 : ℝ) else 0)) ∧
    (∀ (v : V) (t : ℝ), 0 ≤ t → t ≤ 1 →
      LuriaProductCubeConditionalExpectation v t (fun _ => (1 : ℝ)) = 1) ∧
    (∀ (v : V) (t : ℝ), 0 ≤ t → t ≤ 1 →
      LuriaProductCubeConditionalProbability v t (fun _ => True) = 1) := by
-- BODY
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro v t B hB hfinite
    unfold LuriaProductCubeConditionalProbability
    apply congrArg (LuriaProductCubeConditionalExpectation v t)
    funext ω
    by_cases hω : B ω <;> simp [hω]
  · intro v t h0 h1
    have hmass :=
      (LuriaProductCubeMeasureNormalization (V := V)).1
    simp [LuriaProductCubeConditionalExpectation, h0, h1,
      MeasureTheory.measureReal_def, hmass]
  · intro v t h0 h1
    simp [LuriaProductCubeConditionalProbability,
      LuriaProductCubeConditionalExpectation, h0, h1,
      MeasureTheory.measureReal_def,
      (LuriaProductCubeMeasureNormalization (V := V)).1]

end EntropyMethodsFormalization
