import EntropyMethodsFormalization.LuriaFiniteProductPriorityConcreteStage

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFirstConditionedExpectationNormalForm]
theorem LuriaFirstConditionedExpectationNormalForm {V : Type*} [Fintype V]
    [DecidableEq V] {matchingEdge : V → Finset V}
    (stage : LuriaFiniteProductPriorityConcreteStage matchingEdge) :
    ∀ (v : V) (t : ℝ) (G : stage.C.PrioritySample → ℝ),
      stage.C.boundedFiniteComparison G →
      ∀ (ι : Type) [Fintype ι] (c : ι → ℝ)
        (B : ι → stage.C.PrioritySample → Prop) [∀ i, DecidablePred (B i)],
        (∀ i, stage.C.eventFiniteComparison (B i)) →
        (∀ ω : stage.C.PrioritySample,
          G ω =
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0)) →
        0 < stage.C.conditionalProbabilityGivenAlpha v t
          (stage.firstnessEvent v t) →
        stage.conditionalExpectationGivenAlphaAndFirst v t G =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                stage.conditionalExpectationGivenAlphaAndFirst v t
                  (fun ω => if B i ω then (1 : ℝ) else 0)) := by
-- BODY
  classical
  intro v t G hG ι hι c B hDec hB hpoint hfirstPos
  let F : stage.C.PrioritySample → Prop := stage.firstnessEvent v t
  haveI : DecidablePred F := stage.firstnessEvent_decidable v t
  let P : ℝ := stage.C.conditionalProbabilityGivenAlpha v t F
  let R : ℝ :=
    (Finset.univ : Finset ι).sum
      (fun i =>
        c i *
          stage.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => if B i ω then (1 : ℝ) else 0))
  have hPpos : 0 < P := by
    simpa [P, F] using hfirstPos
  have hFB : ∀ i : ι,
      stage.C.eventFiniteComparison (fun ω => F ω ∧ B i ω) := by
    intro i
    exact stage.C.event_inter F (B i)
      (stage.eventFiniteComparison_firstness v t) (hB i)
  have htrunc_congr :
      stage.C.conditionalExpectationGivenAlpha v t
          (fun ω =>
            letI := stage.firstnessEvent_decidable v t
            if stage.firstnessEvent v t ω then G ω else 0) =
        stage.C.conditionalExpectationGivenAlpha v t
          (fun ω =>
            (Finset.univ : Finset ι).sum
              (fun i => c i *
                if (F ω ∧ B i ω) then (1 : ℝ) else 0)) := by
    apply stage.C.conditionalExpectationGivenAlpha_fiber_congr
    intro ω _hω
    by_cases hFω : F ω
    · calc
        (letI := stage.firstnessEvent_decidable v t
          if stage.firstnessEvent v t ω then G ω else 0) = G ω := by
            simp [F] at hFω
            simp [hFω]
        _ =
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0) := hpoint ω
        _ =
            (Finset.univ : Finset ι).sum
              (fun i => c i *
                if (F ω ∧ B i ω) then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              by_cases hBi : B i ω <;> simp [hFω, hBi]
    · calc
        (letI := stage.firstnessEvent_decidable v t
          if stage.firstnessEvent v t ω then G ω else 0) = 0 := by
            simp [F] at hFω
            simp [hFω]
        _ =
            (Finset.univ : Finset ι).sum
              (fun i => c i *
                if (F ω ∧ B i ω) then (1 : ℝ) else 0) := by
              simp [hFω]
  have hlin :
      stage.C.conditionalExpectationGivenAlpha v t
          (fun ω =>
            (Finset.univ : Finset ι).sum
              (fun i => c i *
                if (F ω ∧ B i ω) then (1 : ℝ) else 0)) =
        (Finset.univ : Finset ι).sum
          (fun i =>
            c i *
              stage.C.conditionalExpectationGivenAlpha v t
                (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0)) := by
    exact stage.C.conditionalExpectation_finite_linear_combination
      v t ι c (fun i ω => F ω ∧ B i ω) hFB
  have hterm : ∀ i : ι,
      stage.C.conditionalExpectationGivenAlpha v t
          (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0) =
        P *
          stage.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => if B i ω then (1 : ℝ) else 0) := by
    intro i
    have hbounded :
        stage.C.boundedFiniteComparison
          (fun ω => if B i ω then (1 : ℝ) else 0) :=
      stage.C.bounded_indicator (B i) (hB i)
    have hnorm := stage.firstnessNormalization v t
      (fun ω => if B i ω then (1 : ℝ) else 0) hbounded
    have hleft :
        stage.C.conditionalExpectationGivenAlpha v t
            (fun ω => if F ω then
              (if B i ω then (1 : ℝ) else 0) else 0) =
          stage.C.conditionalExpectationGivenAlpha v t
            (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0) := by
      apply stage.C.conditionalExpectationGivenAlpha_fiber_congr
      intro ω _hω
      by_cases hFω : F ω <;> by_cases hBi : B i ω <;> simp [hFω, hBi]
    calc
      stage.C.conditionalExpectationGivenAlpha v t
          (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0)
          =
        stage.C.conditionalExpectationGivenAlpha v t
            (fun ω => if F ω then
              (if B i ω then (1 : ℝ) else 0) else 0) := hleft.symm
      _ = P *
          stage.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => if B i ω then (1 : ℝ) else 0) := by
            simpa [P, F] using hnorm
  have hsum :
      (Finset.univ : Finset ι).sum
          (fun i =>
            c i *
              stage.C.conditionalExpectationGivenAlpha v t
                (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0)) =
        P * R := by
    simp only [R]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [hterm i]
    ring
  have hnormG := stage.firstnessNormalization v t G hG
  have hmul : P * stage.conditionalExpectationGivenAlphaAndFirst v t G = P * R := by
    calc
      P * stage.conditionalExpectationGivenAlphaAndFirst v t G =
          stage.C.conditionalExpectationGivenAlpha v t
            (fun ω =>
              letI := stage.firstnessEvent_decidable v t
              if stage.firstnessEvent v t ω then G ω else 0) := by
            simpa [P] using hnormG.symm
      _ =
          stage.C.conditionalExpectationGivenAlpha v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i *
                  if (F ω ∧ B i ω) then (1 : ℝ) else 0)) := htrunc_congr
      _ =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                stage.C.conditionalExpectationGivenAlpha v t
                  (fun ω => if (F ω ∧ B i ω) then (1 : ℝ) else 0)) := hlin
      _ = P * R := hsum
  exact mul_left_cancel₀ hPpos.ne' hmul

end EntropyMethodsFormalization
