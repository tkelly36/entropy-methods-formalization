import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent
import EntropyMethodsFormalization.LuriaProductCubeSectionFiniteComparisonEvent
import EntropyMethodsFormalization.LuriaProductCubeMeasureNormalization

universe u

open MeasureTheory
open scoped ENNReal

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeConditionalProbabilityInterZero]
theorem LuriaProductCubeConditionalProbabilityInterZero {V : Type u}
    [Fintype V] [DecidableEq V] (v : V) (t : ℝ)
    (F B : LuriaProductCube V → Prop) [DecidablePred F] [DecidablePred B]
    (hF : LuriaProductCubeFiniteComparisonEvent F)
    (hB : LuriaProductCubeFiniteComparisonEvent B)
    (hzero : LuriaProductCubeConditionalProbability v t F = 0) :
    LuriaProductCubeConditionalProbability v t (fun ω => F ω ∧ B ω) = 0 := by
-- BODY
  classical
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · let upd : LuriaProductCube V → LuriaProductCube V := fun η =>
      ⟨Function.update η.1 v t, by
        intro a
        by_cases ha : a = v
        · subst ha
          simp [Function.update, ht]
        · simpa [Function.update, ha] using η.2 a⟩
    let μ : Measure (LuriaProductCube V) := LuriaProductCubeMeasure (V := V)
    let SF : Set (LuriaProductCube V) := {η | F (upd η)}
    let SFB : Set (LuriaProductCube V) := {η | F (upd η) ∧ B (upd η)}
    have hFB : LuriaProductCubeFiniteComparisonEvent (fun ω => F ω ∧ B ω) :=
      LuriaProductCubeFiniteComparisonEvent.inter F B hF hB
    rcases LuriaProductCubeSectionFiniteComparisonEvent (V := V) v t ht.1 ht.2 F hF with
      ⟨DF, hDF, hDFsec⟩
    rcases LuriaProductCubeSectionFiniteComparisonEvent (V := V) v t ht.1 ht.2
        (fun ω => F ω ∧ B ω) hFB with
      ⟨DFB, hDFB, hDFBsec⟩
    rcases LuriaProductCubeAnalyticFieldFacts.{u, u} (V := V) with ⟨_, hmeas⟩
    have hDFmeas : MeasurableSet {η : LuriaProductCube V | DF η} := hmeas DF hDF
    have hDFBmeas : MeasurableSet {η : LuriaProductCube V | DFB η} := hmeas DFB hDFB
    have hSFmeas : MeasurableSet SF := by
      convert hDFmeas using 1
      ext η
      exact (hDFsec η).symm
    have hSFBmeas : MeasurableSet SFB := by
      convert hDFBmeas using 1
      ext η
      exact (hDFBsec η).symm
    have h_intF :
        (∫ η, (if F (upd η) then (1 : ℝ) else 0) ∂μ) = μ.real SF := by
      have h :
          (fun η : LuriaProductCube V => if F (upd η) then (1 : ℝ) else 0) =
            SF.indicator (fun _ => (1 : ℝ)) := by
        ext η
        simp [SF, Set.indicator]
      rw [h]
      simp [MeasureTheory.integral_indicator_const (μ := μ) (s := SF) (1 : ℝ) hSFmeas]
    have h_intFB :
        (∫ η, (if F (upd η) ∧ B (upd η) then (1 : ℝ) else 0) ∂μ) = μ.real SFB := by
      have h :
          (fun η : LuriaProductCube V =>
              if F (upd η) ∧ B (upd η) then (1 : ℝ) else 0) =
            SFB.indicator (fun _ => (1 : ℝ)) := by
        ext η
        simp [SFB, Set.indicator]
      rw [h]
      simp [MeasureTheory.integral_indicator_const (μ := μ) (s := SFB) (1 : ℝ) hSFBmeas]
    have hrealF : μ.real SF = 0 := by
      rw [← h_intF]
      rw [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation] at hzero
      simp [ht] at hzero
      calc
        (∫ η, (if F (upd η) then (1 : ℝ) else 0) ∂μ) =
            ∫ ω, (@ite ℝ (F ⟨Function.update ω.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using ω.2 a⟩)
              (Classical.propDecidable _) (1 : ℝ) 0)
              ∂(LuriaProductCubeMeasure (V := V)) := by
          simp [μ]
          apply MeasureTheory.integral_congr_ae
          filter_upwards with η
          have hu : upd η =
              ⟨Function.update η.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using η.2 a⟩ := Subtype.ext rfl
          by_cases h : F (upd η) <;> simp [hu]
        _ = 0 := hzero
    have hμF : μ SF = 0 := by
      have hor := (ENNReal.toReal_eq_zero_iff (μ SF)).1 hrealF
      rcases hor with h0 | htop
      · exact h0
      · have hne : μ SF ≠ ∞ := by
          have hle : μ SF ≤ μ Set.univ := measure_mono (Set.subset_univ SF)
          intro hInf
          have : (∞ : ℝ≥0∞) ≤ (1 : ℝ≥0∞) := by
            calc
              (∞ : ℝ≥0∞) = μ SF := by simp [hInf]
              _ ≤ μ Set.univ := hle
              _ = 1 := by
                simpa [μ] using (LuriaProductCubeMeasureNormalization (V := V)).1
          norm_num at this
        exact (hne htop).elim
    have hμFB : μ SFB = 0 := by
      apply Measure.mono_null
      · intro η hη
        exact hη.1
      · exact hμF
    have hrealFB : μ.real SFB = 0 := by
      simp [Measure.real, hμFB]
    rw [← h_intFB] at hrealFB
    rw [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation]
    simp [ht]
    calc
      (∫ ω,
        (@ite ℝ (F ⟨Function.update ω.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using ω.2 a⟩ ∧
            B ⟨Function.update ω.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using ω.2 a⟩)
            (Classical.propDecidable _) (1 : ℝ) 0)
        ∂(LuriaProductCubeMeasure (V := V))) =
          ∫ η, (if F (upd η) ∧ B (upd η) then (1 : ℝ) else 0) ∂μ := by
        simp [μ]
        apply MeasureTheory.integral_congr_ae
        filter_upwards with η
        have hu : upd η =
            ⟨Function.update η.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using η.2 a⟩ := Subtype.ext rfl
        by_cases h : F (upd η) ∧ B (upd η) <;> simp [hu]
      _ = 0 := hrealFB
  · simp [LuriaProductCubeConditionalProbability, LuriaProductCubeConditionalExpectation, ht]

end EntropyMethodsFormalization
