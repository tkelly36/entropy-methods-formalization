import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeSectionFiniteComparisonEvent

universe u

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeFiniteLinearity]
theorem LuriaProductCubeFiniteLinearity {V : Type u} [Fintype V]
    [DecidableEq V] :
    (∀ (ι : Type) [Fintype ι] (c : ι → ℝ)
      (B : ι → LuriaProductCube V → Prop) [∀ i, DecidablePred (B i)],
      (∀ i, LuriaProductCubeFiniteComparisonEvent (B i)) →
        LuriaProductCubeUnconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                LuriaProductCubeUnconditionalExpectation
                  (fun ω => if B i ω then (1 : ℝ) else 0))) ∧
    (∀ (v : V) (t : ℝ) (ι : Type) [Fintype ι] (c : ι → ℝ)
      (B : ι → LuriaProductCube V → Prop) [∀ i, DecidablePred (B i)],
      (∀ i, LuriaProductCubeFiniteComparisonEvent (B i)) →
        LuriaProductCubeConditionalExpectation v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                LuriaProductCubeConditionalExpectation v t
                  (fun ω => if B i ω then (1 : ℝ) else 0))) := by
-- BODY
  classical
  let μ : Measure (LuriaProductCube V) := LuriaProductCubeMeasure (V := V)
  have hIntFacts :
      ∀ G : LuriaProductCube V → ℝ,
        LuriaProductCubeBoundedFiniteComparison.{u, 0} G → Integrable G μ := by
    intro G hG
    simpa [μ] using
      (LuriaProductCubeAnalyticFieldFacts (V := V)).1 G hG
  constructor
  · intro ι _ c B _ hB
    have hIntTerm : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun ω : LuriaProductCube V =>
          c i * if B i ω then (1 : ℝ) else 0) μ := by
      intro i hi
      have hInd : Integrable (fun ω : LuriaProductCube V =>
          if B i ω then (1 : ℝ) else 0) μ :=
        hIntFacts _
          (LuriaProductCubeBoundedFiniteComparison.indicator (B i) (hB i))
      simpa [mul_comm, mul_left_comm, mul_assoc] using hInd.const_mul (c i)
    calc
      LuriaProductCubeUnconditionalExpectation
          (fun ω =>
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0))
          =
          ∫ ω,
            (Finset.univ : Finset ι).sum
              (fun i => c i * if B i ω then (1 : ℝ) else 0) ∂μ := by
            simp [LuriaProductCubeUnconditionalExpectation, μ]
      _ =
          (Finset.univ : Finset ι).sum
            (fun i => ∫ ω, c i * if B i ω then (1 : ℝ) else 0 ∂μ) := by
            exact integral_finset_sum (Finset.univ : Finset ι) hIntTerm
      _ =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i * ∫ ω, (if B i ω then (1 : ℝ) else 0) ∂μ) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            simpa [mul_ite, mul_zero, mul_one] using
              (integral_const_mul (c i)
                (fun ω : LuriaProductCube V =>
                  if B i ω then (1 : ℝ) else 0) (μ := μ))
      _ =
          (Finset.univ : Finset ι).sum
            (fun i =>
              c i *
                LuriaProductCubeUnconditionalExpectation
                  (fun ω => if B i ω then (1 : ℝ) else 0)) := by
            simp [LuriaProductCubeUnconditionalExpectation, μ]
  · intro v t ι _ c B _ hB
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · let D : ι → LuriaProductCube V → Prop := fun i =>
        Classical.choose
          (LuriaProductCubeSectionFiniteComparisonEvent (V := V)
            v t ht.1 ht.2 (B i) (hB i))
      have hDfinite : ∀ i, LuriaProductCubeFiniteComparisonEvent (D i) := by
        intro i
        exact (Classical.choose_spec
          (LuriaProductCubeSectionFiniteComparisonEvent (V := V)
            v t ht.1 ht.2 (B i) (hB i))).1
      have hDsection : ∀ i η,
          (D i η ↔
            B i ⟨Function.update η.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update]
                exact ⟨ht.1, ht.2⟩
              · simpa [Function.update, ha] using η.2 a⟩) := by
        intro i
        exact (Classical.choose_spec
          (LuriaProductCubeSectionFiniteComparisonEvent (V := V)
            v t ht.1 ht.2 (B i) (hB i))).2
      have hIntDTerm : ∀ i ∈ (Finset.univ : Finset ι),
          Integrable (fun η : LuriaProductCube V =>
            c i * if D i η then (1 : ℝ) else 0) μ := by
        intro i hi
        have hInd : Integrable (fun η : LuriaProductCube V =>
            if D i η then (1 : ℝ) else 0) μ :=
          hIntFacts _
            (LuriaProductCubeBoundedFiniteComparison.indicator (D i) (hDfinite i))
        simpa [mul_comm, mul_left_comm, mul_assoc] using hInd.const_mul (c i)
      have hLeftSection :
          (fun η : LuriaProductCube V =>
            (Finset.univ : Finset ι).sum
              (fun i => c i *
                if B i ⟨Function.update η.1 v t, by
                  intro a
                  by_cases ha : a = v
                  · subst ha
                    simp [Function.update, ht]
                  · simpa [Function.update, ha] using η.2 a⟩
                then (1 : ℝ) else 0))
            =ᵐ[μ]
          (fun η : LuriaProductCube V =>
            (Finset.univ : Finset ι).sum
              (fun i => c i * if D i η then (1 : ℝ) else 0)) := by
        filter_upwards with η
        refine Finset.sum_congr rfl ?_
        intro i hi
        congr 1
        apply if_congr
        · have hsub :
              (⟨Function.update η.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using η.2 a⟩ :
                  LuriaProductCube V) =
              ⟨Function.update η.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update]
                  exact ⟨ht.1, ht.2⟩
                · simpa [Function.update, ha] using η.2 a⟩ := by
              apply Subtype.ext
              rfl
          exact ((hDsection i η).trans (by rw [hsub])).symm
        · rfl
        · rfl
      have hOneSection : ∀ i,
          (fun η : LuriaProductCube V =>
            if B i ⟨Function.update η.1 v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht]
              · simpa [Function.update, ha] using η.2 a⟩
            then (1 : ℝ) else 0)
            =ᵐ[μ]
          (fun η : LuriaProductCube V => if D i η then (1 : ℝ) else 0) := by
        intro i
        filter_upwards with η
        apply if_congr
        · have hsub :
              (⟨Function.update η.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update, ht]
                · simpa [Function.update, ha] using η.2 a⟩ :
                  LuriaProductCube V) =
              ⟨Function.update η.1 v t, by
                intro a
                by_cases ha : a = v
                · subst ha
                  simp [Function.update]
                  exact ⟨ht.1, ht.2⟩
                · simpa [Function.update, ha] using η.2 a⟩ := by
              apply Subtype.ext
              rfl
          exact ((hDsection i η).trans (by rw [hsub])).symm
        · rfl
        · rfl
      calc
        LuriaProductCubeConditionalExpectation v t
            (fun ω =>
              (Finset.univ : Finset ι).sum
                (fun i => c i * if B i ω then (1 : ℝ) else 0))
            =
            ∫ η,
              (Finset.univ : Finset ι).sum
                (fun i => c i *
                  if B i ⟨Function.update η.1 v t, by
                    intro a
                    by_cases ha : a = v
                    · subst ha
                      simp [Function.update, ht]
                    · simpa [Function.update, ha] using η.2 a⟩
                  then (1 : ℝ) else 0) ∂μ := by
              simp [LuriaProductCubeConditionalExpectation, ht, μ]
        _ =
            ∫ η,
              (Finset.univ : Finset ι).sum
                (fun i => c i * if D i η then (1 : ℝ) else 0) ∂μ := by
              exact integral_congr_ae hLeftSection
        _ =
            (Finset.univ : Finset ι).sum
              (fun i => ∫ η, c i * if D i η then (1 : ℝ) else 0 ∂μ) := by
              exact integral_finset_sum (Finset.univ : Finset ι) hIntDTerm
        _ =
            (Finset.univ : Finset ι).sum
              (fun i => c i * ∫ η, (if D i η then (1 : ℝ) else 0) ∂μ) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              simpa [mul_ite, mul_zero, mul_one] using
                (integral_const_mul (c i)
                  (fun η : LuriaProductCube V =>
                    if D i η then (1 : ℝ) else 0) (μ := μ))
        _ =
            (Finset.univ : Finset ι).sum
              (fun i =>
                c i *
                  LuriaProductCubeConditionalExpectation v t
                    (fun ω => if B i ω then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              congr 1
              rw [LuriaProductCubeConditionalExpectation]
              simp only [ht]
              exact (integral_congr_ae (hOneSection i)).symm
    · simp [LuriaProductCubeConditionalExpectation, ht]

end EntropyMethodsFormalization
