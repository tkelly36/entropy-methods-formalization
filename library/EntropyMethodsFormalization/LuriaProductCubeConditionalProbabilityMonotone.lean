import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeConditionalExpectation
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeSectionFiniteComparisonEvent

universe u

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeConditionalProbabilityMonotone]
theorem LuriaProductCubeConditionalProbabilityMonotone {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (B D : LuriaProductCube V → Prop) [DecidablePred B] [DecidablePred D]
    (hB : LuriaProductCubeFiniteComparisonEvent B)
    (hD : LuriaProductCubeFiniteComparisonEvent D)
    (himp : ∀ ω : LuriaProductCube V, ω.1 v = t → B ω → D ω) :
    LuriaProductCubeConditionalProbability v t B ≤
      LuriaProductCubeConditionalProbability v t D := by
-- BODY
  classical
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · rw [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation]
    rw [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation]
    simp only [ht]
    obtain ⟨Bsec, hBsec, hBiff⟩ :=
      LuriaProductCubeSectionFiniteComparisonEvent (V := V) v t ht.1 ht.2 B hB
    obtain ⟨Dsec, hDsec, hDiff⟩ :=
      LuriaProductCubeSectionFiniteComparisonEvent (V := V) v t ht.1 ht.2 D hD
    refine integral_mono ?_ ?_ ?_
    · exact (LuriaProductCubeAnalyticFieldFacts.{u, u} (V := V)).1
        (fun ω => if Bsec ω then (1 : ℝ) else 0)
        (LuriaProductCubeBoundedFiniteComparison.indicator Bsec hBsec) |>.congr
        (by
          filter_upwards with ω
          have hiff := hBiff ω
          by_cases h : Bsec ω
          · have hb : B ⟨Function.update ω.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using ω.2 a⟩ := hiff.mp h
            simp [h, hb]
          · have hb : ¬ B ⟨Function.update ω.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using ω.2 a⟩ := fun hb => h (hiff.mpr hb)
            simp [h, hb])
    · exact (LuriaProductCubeAnalyticFieldFacts.{u, u} (V := V)).1
        (fun ω => if Dsec ω then (1 : ℝ) else 0)
        (LuriaProductCubeBoundedFiniteComparison.indicator Dsec hDsec) |>.congr
        (by
          filter_upwards with ω
          have hiff := hDiff ω
          by_cases h : Dsec ω
          · have hd : D ⟨Function.update ω.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using ω.2 a⟩ := hiff.mp h
            simp [h, hd]
          · have hd : ¬ D ⟨Function.update ω.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using ω.2 a⟩ := fun hd => h (hiff.mpr hd)
            simp [h, hd])
    · intro ω
      by_cases hω :
          B ⟨Function.update ω.1 v t, by
            intro a
            by_cases ha : a = v
            · subst ha
              simp [Function.update, ht]
            · simpa [Function.update, ha] using ω.2 a⟩
      · have hDω :
            D ⟨Function.update ω.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using ω.2 a⟩ :=
          himp _ (by simp [Function.update]) hω
        simp [hω, hDω]
      · by_cases hDω :
            D ⟨Function.update ω.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using ω.2 a⟩ <;>
            simp [hω, hDω]
  · simp [LuriaProductCubeConditionalProbability,
      LuriaProductCubeConditionalExpectation, ht]

end EntropyMethodsFormalization
