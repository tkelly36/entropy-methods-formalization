import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeFiberCongruence]
theorem LuriaProductCubeFiberCongruence {V : Type u} [Fintype V]
    [DecidableEq V] :
    (∀ (v : V) (t : ℝ) (G H : LuriaProductCube V → ℝ),
      (∀ ω : LuriaProductCube V, ω.1 v = t → G ω = H ω) →
        LuriaProductCubeConditionalExpectation v t G =
          LuriaProductCubeConditionalExpectation v t H) ∧
    (∀ (v : V) (t : ℝ) (B D : LuriaProductCube V → Prop),
      (∀ ω : LuriaProductCube V, ω.1 v = t → (B ω ↔ D ω)) →
        LuriaProductCubeConditionalProbability v t B =
          LuriaProductCubeConditionalProbability v t D) := by
-- BODY
  classical
  let functionCongruence :
      ∀ (v : V) (t : ℝ) (G H : LuriaProductCube V → ℝ),
        (∀ ω : LuriaProductCube V, ω.1 v = t → G ω = H ω) →
          LuriaProductCubeConditionalExpectation v t G =
            LuriaProductCubeConditionalExpectation v t H := by
    intro v t G H hGH
    unfold LuriaProductCubeConditionalExpectation
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · simp [ht]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with ω
      apply hGH
      simp
    · simp [ht]
  refine ⟨functionCongruence, ?_⟩
  intro v t B D hBD
  unfold LuriaProductCubeConditionalProbability
  apply functionCongruence
  intro ω hω
  by_cases hB : B ω
  · have hD : D ω := (hBD ω hω).mp hB
    simp [hB, hD]
  · have hD : ¬ D ω := fun hD => hB ((hBD ω hω).mpr hD)
    simp [hB, hD]

end EntropyMethodsFormalization
