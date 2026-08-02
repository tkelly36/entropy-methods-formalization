import Tablet.LuriaProductCubeConditionalExpectation
import Tablet.LuriaProductCubeConditionalProbability
import Tablet.LuriaProductCubeConditionalProbabilityMonotone
import Tablet.LuriaProductCubeSectionNormalization

universe u

-- [TABLET NODE: LuriaProductCubeConditionalProbabilityLeOne]
theorem LuriaProductCubeConditionalProbabilityLeOne {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (B : LuriaProductCube V → Prop) [DecidablePred B]
    (hB : LuriaProductCubeFiniteComparisonEvent B) :
    LuriaProductCubeConditionalProbability v t B ≤ 1 := by
-- BODY
  classical
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · have hle :=
      LuriaProductCubeConditionalProbabilityMonotone (V := V) v t B
        (fun _ : LuriaProductCube V => True) hB
        LuriaProductCubeFiniteComparisonEvent.whole (by intro ω hω h; trivial)
    have hone :
        LuriaProductCubeConditionalProbability v t
            (fun _ : LuriaProductCube V => True) = 1 := by
      exact (LuriaProductCubeSectionNormalization (V := V)).2.2 v t ht.1 ht.2
    simpa [hone] using hle
  · simp [LuriaProductCubeConditionalProbability,
      LuriaProductCubeConditionalExpectation, ht]
