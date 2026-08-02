import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeSupportExtras
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeConditionalExpectation
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityNonnegative
import EntropyMethodsFormalization.LuriaProductCubeCoordinateDisintegration
import EntropyMethodsFormalization.LuriaProductCubeFiberCongruence
import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent
import EntropyMethodsFormalization.LuriaProductCubeFiniteLinearity
import EntropyMethodsFormalization.LuriaProductCubeLowerTailSectionProbability
import EntropyMethodsFormalization.LuriaProductCubeMeasure
import EntropyMethodsFormalization.LuriaProductCubeMeasureNormalization
import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingCellSupport
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaProductCubeSectionNormalization
import EntropyMethodsFormalization.LuriaProductCubeUnconditionalExpectation

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityProductCubeSupportPackage]
theorem LuriaFiniteProductPriorityProductCubeSupportPackage {V : Type u}
    [Fintype V] [DecidableEq V] :
    Nonempty
      { C : FiniteProductCubeSupport.{u, u, w, 0, 0} V //
        (∃ realize :
            C.PrioritySample ≃
              { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 },
            (∀ (ω : C.PrioritySample) (a : V),
              C.priority ω a = (realize ω).1 a) ∧
            (∀ G : C.PrioritySample → ℝ,
              C.unconditionalExpectation G =
                LuriaProductCubeUnconditionalExpectation
                  (fun α : LuriaProductCube V => G (realize.symm α))) ∧
            (∀ ω : C.PrioritySample,
              C.priorityOrdering ω =
                LuriaProductCubePriorityOrdering (realize ω)) ∧
            C.priorityOrderingLaw = LuriaProductCubePriorityOrderingLaw) ∧
          LuriaFiniteProductPriorityProductCubeSupportExtras.{u, w} C } := by
-- BODY
  classical
  let Cube := { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 }
  let realize : Cube ≃ Cube := Equiv.refl Cube
  rcases LuriaProductCubeMeasureNormalization (V := V) with
    ⟨h_measure_univ, h_uncond_one⟩
  rcases LuriaProductCubeAnalyticFieldFacts.{u, w} (V := V) with
    ⟨h_integrable, h_measurable⟩
  rcases LuriaProductCubeSectionNormalization (V := V) with
    ⟨h_indicator, h_cond_one, h_prob_univ⟩
  rcases LuriaProductCubeLowerTailSectionProbability (V := V) with
    ⟨h_lower_tail, h_lower_tail_outside⟩
  rcases LuriaProductCubeFiniteLinearity (V := V) with
    ⟨h_uncond_linear, h_cond_linear⟩
  have h_disintegration := LuriaProductCubeCoordinateDisintegration.{u, w} (V := V)
  rcases LuriaProductCubeFiberCongruence (V := V) with
    ⟨h_expect_fiber, h_prob_fiber⟩
  let C : FiniteProductCubeSupport.{u, u, w, 0, 0} V := {
    PrioritySample := Cube
    measurableSpace := inferInstance
    measure := LuriaProductCubeMeasure (V := V)
    priority := fun ω a => ω.1 a
    unconditionalExpectation := LuriaProductCubeUnconditionalExpectation
    conditionalExpectationGivenAlpha := LuriaProductCubeConditionalExpectation
    conditionalProbabilityGivenAlpha := LuriaProductCubeConditionalProbability
    boundedFiniteComparison := LuriaProductCubeBoundedFiniteComparison.{u, w}
    eventFiniteComparison := LuriaProductCubeFiniteComparisonEvent
    priorityOrdering := LuriaProductCubePriorityOrdering
    priorityOrderingLaw := LuriaProductCubePriorityOrderingLaw
    event_priority_lt_priority := by
      intro x y
      exact LuriaProductCubeFiniteComparisonEvent.priority_lt_priority x y
    event_priority_eq_priority := by
      intro x y
      exact LuriaProductCubeFiniteComparisonEvent.priority_eq_priority x y
    event_priorityOrdering_eq := by
      intro ρ
      exact LuriaProductCubePriorityOrderingCellSupport (V := V) ρ
    event_priority_lt_const := by
      intro x c
      exact LuriaProductCubeFiniteComparisonEvent.priority_lt_const x c
    event_const_lt_priority := by
      intro x c
      exact LuriaProductCubeFiniteComparisonEvent.const_lt_priority x c
    event_compl := by
      intro B hB
      exact LuriaProductCubeFiniteComparisonEvent.compl B hB
    event_inter := by
      intro B D hB hD
      exact LuriaProductCubeFiniteComparisonEvent.inter B D hB hD
    event_union := by
      intro B D hB hD
      exact LuriaProductCubeFiniteComparisonEvent.union B D hB hD
    bounded_const := by
      intro c
      exact LuriaProductCubeBoundedFiniteComparison.const c
    bounded_indicator := by
      intro B hDec hB
      exact LuriaProductCubeBoundedFiniteComparison.indicator B hB
    bounded_finite_linear_combination := by
      intro ι hι c B hDec hB
      exact LuriaProductCubeBoundedFiniteComparison.finite_linear_combination ι c B hB
    priority_mem_unit := by
      intro ω a
      exact ω.2 a
    measure_univ := h_measure_univ
    boundedFiniteComparison_integrable := h_integrable
    eventFiniteComparison_measurable := h_measurable
    conditionalProbability_eq_indicator_expectation :=
      h_indicator
    unconditionalExpectation_const_one := h_uncond_one
    conditionalExpectationGivenAlpha_const_one :=
      h_cond_one
    conditionalProbabilityGivenAlpha_univ := h_prob_univ
    conditionalProbabilityGivenAlpha_nonnegative := by
      intro v t B hDec hB
      exact LuriaProductCubeConditionalProbabilityNonnegative (V := V) v t B
    coordinateLowerTailProbabilityGivenAlpha :=
      h_lower_tail
    coordinateLowerTailProbabilityGivenAlpha_outside :=
      h_lower_tail_outside
    unconditionalExpectation_finite_linear_combination :=
      h_uncond_linear
    unconditionalExpectation_indicator_nonnegative := by
      intro B hDec hB
      let μ : MeasureTheory.Measure (LuriaProductCube V) :=
        LuriaProductCubeMeasure (V := V)
      have hnonneg : 0 ≤ᵐ[μ]
          (fun ω : LuriaProductCube V => if B ω then (1 : ℝ) else 0) := by
        filter_upwards with ω
        by_cases hω : B ω <;> simp [hω]
      simpa [LuriaProductCubeUnconditionalExpectation, μ] using
        MeasureTheory.integral_nonneg_of_ae hnonneg
    unconditionalExpectation_indicator_mono := by
      intro B D hBdec hDdec hB hD hImp
      let μ : MeasureTheory.Measure (LuriaProductCube V) :=
        LuriaProductCubeMeasure (V := V)
      have hBint :
          MeasureTheory.Integrable
            (fun ω : LuriaProductCube V => if B ω then (1 : ℝ) else 0) μ :=
        h_integrable _
          (LuriaProductCubeBoundedFiniteComparison.indicator B hB)
      have hDint :
          MeasureTheory.Integrable
            (fun ω : LuriaProductCube V => if D ω then (1 : ℝ) else 0) μ :=
        h_integrable _
          (LuriaProductCubeBoundedFiniteComparison.indicator D hD)
      have hle :
          (fun ω : LuriaProductCube V => if B ω then (1 : ℝ) else 0) ≤ᵐ[μ]
            (fun ω => if D ω then (1 : ℝ) else 0) := by
        filter_upwards with ω
        by_cases hBω : B ω
        · have hDω : D ω := hImp ω hBω
          simp [hBω, hDω]
        · by_cases hDω : D ω <;> simp [hBω, hDω]
      simpa [LuriaProductCubeUnconditionalExpectation, μ] using
        MeasureTheory.integral_mono_ae hBint hDint hle
    unconditionalExpectation_congr_of_event_null := by
      intro T hTdec hT hTnull G H hGH
      let μ : MeasureTheory.Measure (LuriaProductCube V) :=
        LuriaProductCubeMeasure (V := V)
      have hμ_univ : μ Set.univ = 1 := by
        simpa [μ] using h_measure_univ
      haveI : MeasureTheory.IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
      have hMeas : MeasurableSet {ω : LuriaProductCube V | T ω} :=
        h_measurable T hT
      have hIntegralIndicator :
          ∫ ω : LuriaProductCube V, (if T ω then (1 : ℝ) else 0) ∂μ = 0 := by
        simpa [LuriaProductCubeUnconditionalExpectation, μ] using hTnull
      have hMeasureReal : μ.real {ω : LuriaProductCube V | T ω} = 0 := by
        calc
          μ.real {ω : LuriaProductCube V | T ω}
              = ∫ ω : LuriaProductCube V,
                  ({ω : LuriaProductCube V | T ω}.indicator
                    (fun _ => (1 : ℝ))) ω ∂μ := by
                exact (MeasureTheory.integral_indicator_one (μ := μ) hMeas).symm
          _ = ∫ ω : LuriaProductCube V,
                  (if T ω then (1 : ℝ) else 0) ∂μ := by
                apply MeasureTheory.integral_congr_ae
                filter_upwards with ω
                simp [Set.indicator]
          _ = 0 := hIntegralIndicator
      have hMeasureZero : μ {ω : LuriaProductCube V | T ω} = 0 := by
        exact (MeasureTheory.measureReal_eq_zero_iff
          (μ := μ) (s := {ω : LuriaProductCube V | T ω})).mp hMeasureReal
      have hae : G =ᵐ[μ] H := by
        have hAeNot : ∀ᵐ ω ∂μ, ¬ T ω := by
          exact MeasureTheory.ae_iff.mpr (by simpa using hMeasureZero)
        filter_upwards [hAeNot] with ω hω
        exact hGH ω hω
      simpa [LuriaProductCubeUnconditionalExpectation, μ] using
        MeasureTheory.integral_congr_ae hae
    conditionalExpectation_finite_linear_combination :=
      h_cond_linear
    coordinateDisintegration := h_disintegration
    conditionalExpectationGivenAlpha_fiber_congr :=
      h_expect_fiber
    conditionalProbabilityGivenAlpha_fiber_congr :=
      h_prob_fiber
  }
  refine ⟨⟨C, ?_⟩⟩
  constructor
  · refine ⟨realize, ?_⟩
    constructor
    · intro ω a
      rfl
    constructor
    · intro G
      rfl
    constructor
    · intro ω
      rfl
    · rfl
  · refine {
      boundedFiniteComparisonNormalForm := ?_
    }
    · intro G hG
      induction hG with
      | const c =>
          refine ⟨ULift.{w, 0} (Fin 1), inferInstance, (fun _ => c),
            (fun _ _ => True), (fun _ => inferInstance), ?_, ?_⟩
          · intro i
            exact LuriaProductCubeFiniteComparisonEvent.whole
          · intro ω
            simp
      | indicator B hB =>
          refine ⟨ULift.{w, 0} (Fin 1), inferInstance, (fun _ => (1 : ℝ)),
            (fun _ => B), (fun _ => inferInstance), ?_, ?_⟩
          · intro i
            exact hB
          · intro ω
            simp
      | finite_linear_combination ι c B hB =>
          refine ⟨ι, inferInstance, c, B, (fun i => inferInstance), ?_, ?_⟩
          · exact hB
          · intro ω
            rfl

end EntropyMethodsFormalization
