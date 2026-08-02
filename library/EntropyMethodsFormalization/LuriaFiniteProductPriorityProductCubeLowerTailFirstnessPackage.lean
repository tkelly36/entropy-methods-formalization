import EntropyMethodsFormalization.LuriaFiniteProductPriorityLowerTailFirstnessStage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeSupportExtras
import EntropyMethodsFormalization.LuriaFiniteProductPriorityProductCubeSupportPackage
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeConditionalExpectation
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityLeOne
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityMonotone
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityNonnegative
import EntropyMethodsFormalization.LuriaProductCubeCoordinateDisintegration
import EntropyMethodsFormalization.LuriaProductCubeFiberCongruence
import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent
import EntropyMethodsFormalization.LuriaProductCubeFiniteLinearity
import EntropyMethodsFormalization.LuriaProductCubeFirstnessLowerTailIndependence
import EntropyMethodsFormalization.LuriaProductCubeFirstnessNormalization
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

-- [TABLET NODE: LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage]
theorem LuriaFiniteProductPriorityProductCubeLowerTailFirstnessPackage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty
      { stage : LuriaFiniteProductPriorityLowerTailFirstnessStage.{u, u, w, w}
          matchingEdge //
        ∃ realize :
          stage.C.PrioritySample ≃
            { α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 },
          (∀ (ω : stage.C.PrioritySample) (a : V),
            stage.C.priority ω a = (realize ω).1 a) ∧
          (∀ G : stage.C.PrioritySample → ℝ,
            stage.C.unconditionalExpectation G =
              LuriaProductCubeUnconditionalExpectation
                (fun α : LuriaProductCube V => G (realize.symm α))) ∧
          (∀ ω : stage.C.PrioritySample,
            stage.C.priorityOrdering ω =
              LuriaProductCubePriorityOrdering (realize ω)) ∧
          stage.C.priorityOrderingLaw = LuriaProductCubePriorityOrderingLaw ∧
          (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
            [DecidablePred B] → stage.C.eventFiniteComparison B →
              0 ≤ stage.conditionalProbabilityGivenAlphaAndFirst v t B) ∧
          (∀ (v : V) (t : ℝ),
            0 < stage.C.conditionalProbabilityGivenAlpha v t
                (stage.firstnessEvent v t) →
              stage.conditionalProbabilityGivenAlphaAndFirst v t
                (fun _ => True) = 1) ∧
          (∀ (v : V) (t : ℝ) (B : stage.C.PrioritySample → Prop),
            [DecidablePred B] → stage.C.eventFiniteComparison B →
              (∀ ω : stage.C.PrioritySample, stage.C.priority ω v = t →
                (B ω ↔ stage.firstnessEvent v t ω)) →
              0 < stage.C.conditionalProbabilityGivenAlpha v t
                (stage.firstnessEvent v t) →
              stage.conditionalProbabilityGivenAlphaAndFirst v t B = 1) } := by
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
  let hextras : LuriaFiniteProductPriorityProductCubeSupportExtras.{u, w} C := {
    boundedFiniteComparisonNormalForm := by
      intro G hG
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
  }
  let firstness : V → ℝ → C.PrioritySample → Prop := fun v t ω =>
    ∀ u ∈ matchingEdge v, u ≠ v → C.priority ω u < t
  let firstnessMass : V → ℝ → ℝ := fun v t =>
    C.conditionalProbabilityGivenAlpha v t (firstness v t)
  have firstness_event_finite :
      ∀ (v : V) (t : ℝ), C.eventFiniteComparison (firstness v t) := by
    intro v t
    dsimp [firstness]
    induction matchingEdge v using Finset.induction_on with
    | empty =>
        have hbase :
            C.eventFiniteComparison (fun ω => C.priority ω v = C.priority ω v) :=
          C.event_priority_eq_priority v v
        simpa using hbase
    | insert a s ha ih =>
        by_cases hav : a = v
        · simpa [Finset.mem_insert, ha, hav] using ih
        · have haev :
              C.eventFiniteComparison (fun ω => C.priority ω a < t) :=
            C.event_priority_lt_const a t
          have hinter :
              C.eventFiniteComparison
                (fun ω =>
                  C.priority ω a < t ∧
                    (∀ u ∈ s, u ≠ v → C.priority ω u < t)) :=
            C.event_inter _ _ haev ih
          simpa [Finset.mem_insert, ha, hav, and_left_comm, and_assoc, and_comm]
            using hinter
  let conditionalExpectationAndFirst :
      V → ℝ → (C.PrioritySample → ℝ) → ℝ :=
    fun v t G =>
      if 0 ≤ t ∧ t ≤ 1 then
        if firstnessMass v t = 0 then
          C.conditionalExpectationGivenAlpha v t G
        else
          C.conditionalExpectationGivenAlpha v t
              (fun ω =>
                letI := Classical.decPred (firstness v t)
                if firstness v t ω then G ω else 0) /
            firstnessMass v t
      else
        0
  let conditionalProbabilityAndFirst :
      V → ℝ → (C.PrioritySample → Prop) → ℝ :=
    fun v t B =>
      if 0 ≤ t ∧ t ≤ 1 then
        if firstnessMass v t = 0 then
          C.conditionalProbabilityGivenAlpha v t B
        else
          C.conditionalProbabilityGivenAlpha v t
              (fun ω => firstness v t ω ∧ B ω) /
            firstnessMass v t
      else
        0
  let stage : LuriaFiniteProductPriorityLowerTailFirstnessStage.{u, u, w, w}
      matchingEdge := {
    C := C
    conditionalProbabilityGivenAlphaAndFirst := conditionalProbabilityAndFirst
    conditionalExpectationGivenAlphaAndFirst := conditionalExpectationAndFirst
    firstnessEvent := firstness
    firstnessEvent_spec := by
      intro v t ω
      rfl
    firstnessEvent_decidable := by
      intro v t
      exact Classical.decPred (firstness v t)
    conditionalProbabilityGivenAlphaAndFirst_eq_indicator := by
      intro v t B hDec hB
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · by_cases hp : firstnessMass v t = 0
        · simp [conditionalProbabilityAndFirst, conditionalExpectationAndFirst,
            ht, hp, C.conditionalProbability_eq_indicator_expectation v t B hB]
        · have hInter : C.eventFiniteComparison (fun ω => firstness v t ω ∧ B ω) := by
            apply C.event_inter
            · exact firstness_event_finite v t
            · exact hB
          have hProb :=
            C.conditionalProbability_eq_indicator_expectation v t
              (fun ω => firstness v t ω ∧ B ω) hInter
          have hExpect :
              C.conditionalExpectationGivenAlpha v t
                  (fun ω =>
                    if firstness v t ω ∧ B ω then (1 : ℝ) else 0) =
                C.conditionalExpectationGivenAlpha v t
                  (fun ω =>
                    letI := Classical.decPred (firstness v t)
                    if firstness v t ω then
                      if B ω then (1 : ℝ) else 0
                    else 0) := by
            apply C.conditionalExpectationGivenAlpha_fiber_congr
            intro ω hω
            by_cases hf : firstness v t ω <;> by_cases hBω : B ω <;> simp [hf, hBω]
          simp [conditionalProbabilityAndFirst, conditionalExpectationAndFirst, ht, hp]
          rw [hProb, hExpect]
          apply C.conditionalExpectationGivenAlpha_fiber_congr
          intro ω hω
          by_cases hf : firstness v t ω <;> by_cases hBω : B ω <;>
            simp [hf, hBω]
      · simp [conditionalProbabilityAndFirst, conditionalExpectationAndFirst, ht]
    firstnessNormalization := by
      intro v t G hG
      simpa [C, firstness, firstnessMass, conditionalExpectationAndFirst]
        using
          (LuriaProductCubeFirstnessNormalization.{u, w}
            (V := V) matchingEdge v t G hG)
    lowerTailProbabilityGivenAlpha_outside := by
      intro v t A ht
      exact C.coordinateLowerTailProbabilityGivenAlpha_outside v t A ht
    lowerTailProbabilityGivenAlphaAndFirst_outside := by
      intro v t A ht
      have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := by
        rcases ht with ht | ht
        · intro h
          exact (not_le_of_gt ht) h.1
        · intro h
          exact (not_le_of_gt ht) h.2
      simp [conditionalProbabilityAndFirst, hnot]
    boundedFiniteComparisonNormalForm := by
      intro G hG
      exact hextras.boundedFiniteComparisonNormalForm G hG
    conditionalExpectationGivenAlphaAndFirst_finite_linear_combination := by
      intro v t ι hι c B hDec hB
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · by_cases hp : firstnessMass v t = 0
        · simpa [conditionalExpectationAndFirst, ht, hp] using
            C.conditionalExpectation_finite_linear_combination v t ι c B hB
        · let F : C.PrioritySample → Prop := firstness v t
          let BI : ι → C.PrioritySample → Prop := fun i ω => F ω ∧ B i ω
          have hBI : ∀ i : ι, C.eventFiniteComparison (BI i) := by
            intro i
            exact C.event_inter F (B i) (firstness_event_finite v t) (hB i)
          have hlin :=
            C.conditionalExpectation_finite_linear_combination v t ι c BI hBI
          have hfun :
              C.conditionalExpectationGivenAlpha v t
                  (fun ω =>
                    letI := Classical.decPred (firstness v t)
                    if firstness v t ω then
                      (Finset.univ : Finset ι).sum
                        (fun i => c i * if B i ω then (1 : ℝ) else 0)
                    else 0) =
                C.conditionalExpectationGivenAlpha v t
                  (fun ω =>
                    (Finset.univ : Finset ι).sum
                      (fun i => c i * if BI i ω then (1 : ℝ) else 0)) := by
            apply C.conditionalExpectationGivenAlpha_fiber_congr
            intro ω hω
            by_cases hFω : F ω
            · simp [BI, F, hFω]
            · simp [BI, F, hFω]
          calc
            conditionalExpectationAndFirst v t
                (fun ω =>
                  (Finset.univ : Finset ι).sum
                    (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
                C.conditionalExpectationGivenAlpha v t
                    (fun ω =>
                      letI := Classical.decPred (firstness v t)
                      if firstness v t ω then
                        (Finset.univ : Finset ι).sum
                          (fun i => c i * if B i ω then (1 : ℝ) else 0)
                      else 0) / firstnessMass v t := by
                  simp [conditionalExpectationAndFirst, ht, hp]
            _ =
                C.conditionalExpectationGivenAlpha v t
                    (fun ω =>
                      (Finset.univ : Finset ι).sum
                        (fun i => c i * if BI i ω then (1 : ℝ) else 0)) /
                  firstnessMass v t := by
                  rw [hfun]
            _ =
                (Finset.univ : Finset ι).sum
                    (fun i =>
                      c i *
                        C.conditionalExpectationGivenAlpha v t
                          (fun ω => if BI i ω then (1 : ℝ) else 0)) /
                  firstnessMass v t := by
                  rw [hlin]
            _ =
                (Finset.univ : Finset ι).sum
                    (fun i =>
                      c i *
                        (C.conditionalExpectationGivenAlpha v t
                          (fun ω => if BI i ω then (1 : ℝ) else 0) /
                            firstnessMass v t)) := by
                  rw [Finset.sum_div]
                  simp [mul_div_assoc]
            _ =
                (Finset.univ : Finset ι).sum
                  (fun i =>
                    c i *
                      conditionalExpectationAndFirst v t
                        (fun ω => if B i ω then (1 : ℝ) else 0)) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hBIexpect :
                      C.conditionalExpectationGivenAlpha v t
                          (fun ω => if BI i ω then (1 : ℝ) else 0) =
                        C.conditionalExpectationGivenAlpha v t
                          (fun ω =>
                            if firstness v t ω then
                              if B i ω then (1 : ℝ) else 0
                            else 0) := by
                    apply C.conditionalExpectationGivenAlpha_fiber_congr
                    intro ω hω
                    by_cases hFω : F ω <;> by_cases hBω : B i ω <;>
                      simp [BI, F, hFω, hBω]
                  have hsingle :
                      conditionalExpectationAndFirst v t
                          (fun ω => if B i ω then (1 : ℝ) else 0) =
                        C.conditionalExpectationGivenAlpha v t
                            (fun ω =>
                              if firstness v t ω then
                                if B i ω then (1 : ℝ) else 0
                              else 0) /
                          firstnessMass v t := by
                    simp [conditionalExpectationAndFirst, ht, hp]
                  calc
                    c i *
                        (C.conditionalExpectationGivenAlpha v t
                            (fun ω => if BI i ω then (1 : ℝ) else 0) /
                          firstnessMass v t) =
                      c i *
                        (C.conditionalExpectationGivenAlpha v t
                            (fun ω =>
                              if firstness v t ω then
                                if B i ω then (1 : ℝ) else 0
                              else 0) /
                          firstnessMass v t) := by
                        exact congrArg
                          (fun x => c i * (x / firstnessMass v t)) hBIexpect
                    _ =
                      c i *
                        conditionalExpectationAndFirst v t
                          (fun ω => if B i ω then (1 : ℝ) else 0) := by
                        exact congrArg (fun x => c i * x) hsingle.symm
      · simp [conditionalExpectationAndFirst, ht]
    eventFiniteComparison_firstness := by
      intro v t
      exact firstness_event_finite v t
    lowerTailProbabilityGivenAlpha := by
      intro v t A hvA ht0 ht1
      exact C.coordinateLowerTailProbabilityGivenAlpha v t A hvA ht0 ht1
    lowerTailProbabilityGivenAlphaAndFirst := by
      intro v t A hvA hdisj ht0 ht1
      simpa [C, firstness, firstnessMass, conditionalProbabilityAndFirst]
        using
          (LuriaProductCubeFirstnessLowerTailIndependence
            (V := V) matchingEdge v t A hvA hdisj ht0 ht1)
    event_lowerTail := by
      intro v t A
      induction A using Finset.induction_on with
      | empty =>
          have hbase :
              C.eventFiniteComparison
                (fun ω => C.priority ω v = C.priority ω v) :=
            C.event_priority_eq_priority v v
          simpa using hbase
      | insert a s ha ih =>
          have haev :
              C.eventFiniteComparison (fun ω => C.priority ω a < t) :=
            C.event_priority_lt_const a t
          have hinter :
              C.eventFiniteComparison
                (fun ω =>
                  C.priority ω a < t ∧
                    (∀ u ∈ s, C.priority ω u < t)) :=
            C.event_inter _ _ haev ih
          simpa [Finset.mem_insert, ha, and_left_comm, and_assoc, and_comm]
            using hinter
    conditionalProbabilityGivenAlphaAndFirst_le_one := by
      intro v t B hDec hB
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · by_cases hp : firstnessMass v t = 0
        · simpa [C, conditionalProbabilityAndFirst, ht, hp] using
            (LuriaProductCubeConditionalProbabilityLeOne
              (V := V) v t B hB)
        · have hFB :
              LuriaProductCubeFiniteComparisonEvent
                (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) := by
            exact C.event_inter (firstness v t) B
              (firstness_event_finite v t) hB
          have hle :
              LuriaProductCubeConditionalProbability v t
                  (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) ≤
                LuriaProductCubeConditionalProbability v t (firstness v t) := by
            exact LuriaProductCubeConditionalProbabilityMonotone
              (V := V) v t
              (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω)
              (firstness v t) hFB (firstness_event_finite v t)
              (by
                intro ω hω h
                exact h.1)
          have hpos : 0 < firstnessMass v t := by
            have hnonneg :
                0 ≤ firstnessMass v t := by
              dsimp [firstnessMass]
              exact LuriaProductCubeConditionalProbabilityNonnegative
                (V := V) v t (firstness v t)
            exact lt_of_le_of_ne' hnonneg hp
          have hdiv :
              LuriaProductCubeConditionalProbability v t
                  (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) /
                  firstnessMass v t ≤ 1 := by
            rw [div_le_iff₀ hpos]
            simpa [firstnessMass] using hle
          simpa [C, conditionalProbabilityAndFirst, ht, hp, firstnessMass]
            using hdiv
      · simp [conditionalProbabilityAndFirst, ht]
    conditionalProbabilityGivenAlphaAndFirst_mono_of_imp := by
      intro v t B D hBdec hDdec hB hD hfirstPos himp
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · have hp : firstnessMass v t ≠ 0 := by
          simpa [firstnessMass] using ne_of_gt hfirstPos
        have hFB :
            LuriaProductCubeFiniteComparisonEvent
              (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) := by
          exact C.event_inter (firstness v t) B
            (firstness_event_finite v t) hB
        have hFD :
            LuriaProductCubeFiniteComparisonEvent
              (fun ω : LuriaProductCube V => firstness v t ω ∧ D ω) := by
          exact C.event_inter (firstness v t) D
            (firstness_event_finite v t) hD
        have hle :
            LuriaProductCubeConditionalProbability v t
                (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) ≤
              LuriaProductCubeConditionalProbability v t
                (fun ω : LuriaProductCube V => firstness v t ω ∧ D ω) := by
          exact LuriaProductCubeConditionalProbabilityMonotone
            (V := V) v t
            (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω)
            (fun ω : LuriaProductCube V => firstness v t ω ∧ D ω)
            hFB hFD
            (by
              intro ω hω h
              exact ⟨h.1, himp ω hω h.1 h.2⟩)
        have hpos : 0 < firstnessMass v t := by
          simpa [firstnessMass] using hfirstPos
        have hdiv :
            LuriaProductCubeConditionalProbability v t
                (fun ω : LuriaProductCube V => firstness v t ω ∧ B ω) /
                firstnessMass v t ≤
              LuriaProductCubeConditionalProbability v t
                (fun ω : LuriaProductCube V => firstness v t ω ∧ D ω) /
                firstnessMass v t := by
          exact div_le_div_of_nonneg_right hle (le_of_lt hpos)
        simpa [C, conditionalProbabilityAndFirst, ht, hp, firstnessMass]
          using hdiv
      · simp [conditionalProbabilityAndFirst, ht]
    conditionalExpectationGivenAlphaAndFirst_eq_sum_conditionalProbability_of_fiber_first_eq := by
      intro v t S G B hDec hB hfirstPos hpoint
      let F : C.PrioritySample → Prop := firstness v t
      have hmass_ne : firstnessMass v t ≠ 0 := by
        dsimp [firstnessMass]
        exact ne_of_gt hfirstPos
      have hposC : 0 < C.conditionalProbabilityGivenAlpha v t F := by
        simpa [F] using hfirstPos
      have ht : 0 ≤ t ∧ t ≤ 1 := by
        by_contra hnot
        have hzero : C.conditionalProbabilityGivenAlpha v t F = 0 := by
          simp [C, LuriaProductCubeConditionalProbability,
            LuriaProductCubeConditionalExpectation, hnot]
        linarith
      let I := { f : Finset V // f ∈ S }
      let BI : I → C.PrioritySample → Prop := fun i ω => F ω ∧ B i.1 ω
      have hBI : ∀ i : I, C.eventFiniteComparison (BI i) := by
        intro i
        exact C.event_inter F (B i.1) (firstness_event_finite v t) (hB i.1 i.2)
      let n : Nat := Fintype.card I
      let e : I ≃ Fin n := Fintype.equivFin I
      let BFin : Fin n → C.PrioritySample → Prop := fun j => BI (e.symm j)
      have hBFin : ∀ j : Fin n, C.eventFiniteComparison (BFin j) := by
        intro j
        exact hBI (e.symm j)
      have hlin :=
        C.conditionalExpectation_finite_linear_combination
          v t (Fin n) (fun _ : Fin n => (1 : ℝ)) BFin hBFin
      have hfiber :
          C.conditionalExpectationGivenAlpha v t
              (fun ω => if F ω then G ω else 0) =
            C.conditionalExpectationGivenAlpha v t
              (fun ω =>
                (Finset.univ : Finset (Fin n)).sum
                  (fun j => (1 : ℝ) * if BFin j ω then (1 : ℝ) else 0)) := by
        apply C.conditionalExpectationGivenAlpha_fiber_congr
        intro ω hω
        by_cases hFω : F ω
        · have hG := hpoint ω hω hFω
          have hSub :
              S.sum (fun f => if B f ω then (1 : ℝ) else 0) =
                (Finset.univ : Finset I).sum
                  (fun i => if B i.1 ω then (1 : ℝ) else 0) :=
            Finset.sum_subtype S (by intro x; simp) (fun f =>
              if B f ω then (1 : ℝ) else 0)
          have hFin :
              (Finset.univ : Finset I).sum
                  (fun i => if B i.1 ω then (1 : ℝ) else 0) =
                (Finset.univ : Finset (Fin n)).sum
                  (fun j => if B ((e.symm j : I).1) ω then (1 : ℝ) else 0) := by
            exact Fintype.sum_equiv e
              (fun i : I => if B i.1 ω then (1 : ℝ) else 0)
              (fun j : Fin n => if B ((e.symm j : I).1) ω then (1 : ℝ) else 0)
              (by intro i; simp)
          rw [hG, hSub, hFin]
          simp only [hFω, if_true, one_mul]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hBj : B ((e.symm j : I).1) ω <;>
            simp [BFin, BI, hFω, hBj]
        · simp [BFin, BI, hFω]
      calc
        conditionalExpectationAndFirst v t G =
            C.conditionalExpectationGivenAlpha v t
                (fun ω => if F ω then G ω else 0) / firstnessMass v t := by
              have hfun :
                  (fun ω =>
                    letI := Classical.decPred (firstness v t)
                    if firstness v t ω then G ω else 0) =
                    (fun ω => if F ω then G ω else 0) := by
                ext ω
                by_cases hω : firstness v t ω <;> simp [F, hω]
              simp [conditionalExpectationAndFirst, firstnessMass, F, ht,
                hmass_ne, hfun]
        _ =
            C.conditionalExpectationGivenAlpha v t
                (fun ω =>
                  (Finset.univ : Finset (Fin n)).sum
                    (fun j => (1 : ℝ) * if BFin j ω then (1 : ℝ) else 0)) /
              firstnessMass v t := by
              rw [hfiber]
        _ =
            (Finset.univ : Finset (Fin n)).sum
                (fun j =>
                  C.conditionalExpectationGivenAlpha v t
                    (fun ω => if BFin j ω then (1 : ℝ) else 0)) /
              firstnessMass v t := by
              rw [hlin]
              simp
        _ =
            (Finset.univ : Finset (Fin n)).sum
                (fun j =>
                  C.conditionalExpectationGivenAlpha v t
                    (fun ω => if BFin j ω then (1 : ℝ) else 0) /
                    firstnessMass v t) := by
              rw [Finset.sum_div]
        _ =
            (Finset.univ : Finset (Fin n)).sum
              (fun j =>
                conditionalProbabilityAndFirst v t (B ((e.symm j : I).1))) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hInter :
                  C.eventFiniteComparison
                    (fun ω => F ω ∧ B ((e.symm j : I).1) ω) :=
                C.event_inter F (B ((e.symm j : I).1))
                  (firstness_event_finite v t)
                  (hB ((e.symm j : I).1) ((e.symm j : I).2))
              have hprob :=
                C.conditionalProbability_eq_indicator_expectation
                  v t (fun ω => F ω ∧ B ((e.symm j : I).1) ω) hInter
              simp [conditionalProbabilityAndFirst, firstnessMass, F, BFin, BI,
                ht, hmass_ne, hprob]
        _ =
            S.sum
              (fun f => conditionalProbabilityAndFirst v t (B f)) := by
              have hSub :
                  S.sum (fun f => conditionalProbabilityAndFirst v t (B f)) =
                    (Finset.univ : Finset I).sum
                      (fun i => conditionalProbabilityAndFirst v t (B i.1)) :=
                Finset.sum_subtype S (by intro x; simp) (fun f =>
                  conditionalProbabilityAndFirst v t (B f))
              have hFin :
                  (Finset.univ : Finset I).sum
                      (fun i => conditionalProbabilityAndFirst v t (B i.1)) =
                    (Finset.univ : Finset (Fin n)).sum
                      (fun j =>
                        conditionalProbabilityAndFirst v t
                          (B ((e.symm j : I).1))) := by
                exact Fintype.sum_equiv e
                  (fun i : I => conditionalProbabilityAndFirst v t (B i.1))
                  (fun j : Fin n =>
                    conditionalProbabilityAndFirst v t (B ((e.symm j : I).1)))
                  (by intro i; simp)
              rw [hSub, hFin]
  }
  refine ⟨⟨stage, ?_⟩⟩
  refine ⟨realize, ?_⟩
  constructor
  · intro ω a
    rfl
  constructor
  · intro G
    rfl
  constructor
  · intro ω
    rfl
  constructor
  · rfl
  constructor
  · intro v t B hDec hB
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · by_cases hp : firstnessMass v t = 0
      · simpa [stage, conditionalProbabilityAndFirst, ht, hp] using
          C.conditionalProbabilityGivenAlpha_nonnegative v t B hB
      · have hFint : C.eventFiniteComparison (firstness v t) :=
          firstness_event_finite v t
        have hInter :
            C.eventFiniteComparison (fun ω => firstness v t ω ∧ B ω) :=
          C.event_inter (firstness v t) B hFint hB
        have hnum :
            0 ≤ C.conditionalProbabilityGivenAlpha v t
              (fun ω => firstness v t ω ∧ B ω) :=
          C.conditionalProbabilityGivenAlpha_nonnegative v t
            (fun ω => firstness v t ω ∧ B ω) hInter
        have hden_nonneg : 0 ≤ firstnessMass v t := by
          dsimp [firstnessMass]
          exact C.conditionalProbabilityGivenAlpha_nonnegative v t
            (firstness v t) hFint
        have hden_pos : 0 < firstnessMass v t :=
          lt_of_le_of_ne' hden_nonneg hp
        exact by
          simpa [stage, conditionalProbabilityAndFirst, ht, hp] using
            div_nonneg hnum (le_of_lt hden_pos)
    · simp [stage, conditionalProbabilityAndFirst, ht]
  constructor
  · intro v t hpos
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      by_contra hnot
      have hzero : C.conditionalProbabilityGivenAlpha v t (firstness v t) = 0 := by
        simp [C, LuriaProductCubeConditionalProbability,
          LuriaProductCubeConditionalExpectation, hnot]
      have : ¬ 0 < C.conditionalProbabilityGivenAlpha v t (firstness v t) := by
        rw [hzero]
        exact lt_irrefl 0
      exact this hpos
    have hp : firstnessMass v t ≠ 0 := by
      dsimp [firstnessMass]
      exact ne_of_gt hpos
    have hnum :
        C.conditionalProbabilityGivenAlpha v t
            (fun ω => firstness v t ω ∧ True) =
          C.conditionalProbabilityGivenAlpha v t (firstness v t) := by
      apply C.conditionalProbabilityGivenAlpha_fiber_congr
      intro ω hω
      simp
    calc
      stage.conditionalProbabilityGivenAlphaAndFirst v t (fun _ => True) =
          C.conditionalProbabilityGivenAlpha v t
              (fun ω => firstness v t ω ∧ True) / firstnessMass v t := by
            simp [stage, conditionalProbabilityAndFirst, ht, hp]
      _ = C.conditionalProbabilityGivenAlpha v t (firstness v t) /
            firstnessMass v t := by
            rw [hnum]
      _ = 1 := by
            dsimp [firstnessMass]
            exact div_self (ne_of_gt hpos)
  · intro v t B hDec hB hagree hpos
    have ht : 0 ≤ t ∧ t ≤ 1 := by
      by_contra hnot
      have hzero : C.conditionalProbabilityGivenAlpha v t (firstness v t) = 0 := by
        simp [C, LuriaProductCubeConditionalProbability,
          LuriaProductCubeConditionalExpectation, hnot]
      have : ¬ 0 < C.conditionalProbabilityGivenAlpha v t (firstness v t) := by
        rw [hzero]
        exact lt_irrefl 0
      exact this hpos
    have hp : firstnessMass v t ≠ 0 := by
      dsimp [firstnessMass]
      exact ne_of_gt hpos
    have hnum :
        C.conditionalProbabilityGivenAlpha v t
            (fun ω => firstness v t ω ∧ B ω) =
          C.conditionalProbabilityGivenAlpha v t (firstness v t) := by
      apply C.conditionalProbabilityGivenAlpha_fiber_congr
      intro ω hω
      constructor
      · intro h
        exact h.1
      · intro hF
        exact ⟨hF, (hagree ω hω).2 hF⟩
    calc
      stage.conditionalProbabilityGivenAlphaAndFirst v t B =
          C.conditionalProbabilityGivenAlpha v t
              (fun ω => firstness v t ω ∧ B ω) / firstnessMass v t := by
            simp [stage, conditionalProbabilityAndFirst, ht, hp]
      _ = C.conditionalProbabilityGivenAlpha v t (firstness v t) /
            firstnessMass v t := by
            rw [hnum]
      _ = 1 := by
            dsimp [firstnessMass]
            exact div_self (ne_of_gt hpos)

end EntropyMethodsFormalization
