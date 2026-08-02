import EntropyMethodsFormalization.LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaDirectProductFirstnessProbabilityLaws]
theorem LuriaDirectProductFirstnessProbabilityLaws {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty
      { stage : LuriaFiniteProductPriorityDisintegrationStage.{u, u, w, w} matchingEdge //
        (∃ realize :
          stage.C.PrioritySample ≃
            { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 },
          ∀ (ω : stage.C.PrioritySample) (a : V),
            stage.C.priority ω a = (realize ω).1 a) ∧
        (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
          [DecidablePred B] → stage.C.eventFiniteComparison B →
            0 ≤ stage.conditionalProbabilityGivenAlphaAndFirst v t B) ∧
        (∀ (v : V) (t : ℝ),
          0 <
            stage.C.conditionalProbabilityGivenAlpha v t
              (fun ω =>
                ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t) →
            stage.conditionalProbabilityGivenAlphaAndFirst v t
              (fun _ => True) = 1) ∧
        (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
          [DecidablePred B] → stage.C.eventFiniteComparison B →
            (∀ ω : stage.C.PrioritySample, stage.C.priority ω v = t →
              (B ω ↔
                ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t)) →
            0 <
              stage.C.conditionalProbabilityGivenAlpha v t
                (fun ω =>
                  ∀ u ∈ matchingEdge v, u ≠ v → stage.C.priority ω u < t) →
            stage.conditionalProbabilityGivenAlphaAndFirst v t B = 1) } := by
-- BODY
  classical
  rcases
    LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction.{u, w}
      (V := V) matchingEdge with
    ⟨stage, hstage⟩
  rcases hstage with ⟨realize, hpriority, hnonneg, huniv, hconcentrate⟩
  exact ⟨stage, ⟨⟨realize, hpriority⟩, hnonneg, huniv, hconcentrate⟩⟩

end EntropyMethodsFormalization
