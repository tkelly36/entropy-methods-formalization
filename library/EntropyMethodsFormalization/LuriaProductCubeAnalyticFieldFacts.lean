import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeMeasure
import EntropyMethodsFormalization.LuriaProductCubeMeasureNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

universe u w

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeAnalyticFieldFacts]
theorem LuriaProductCubeAnalyticFieldFacts {V : Type u} [Fintype V]
    [DecidableEq V] :
    (∀ G : LuriaProductCube V → ℝ,
      LuriaProductCubeBoundedFiniteComparison.{u, w} G →
        @MeasureTheory.Integrable ℝ _ _ (LuriaProductCube V) _
          G (LuriaProductCubeMeasure (V := V))) ∧
    (∀ B : LuriaProductCube V → Prop,
      LuriaProductCubeFiniteComparisonEvent B →
        @MeasurableSet (LuriaProductCube V) _ {ω : LuriaProductCube V | B ω}) := by
-- BODY
  classical
  let μ : Measure (LuriaProductCube V) := LuriaProductCubeMeasure (V := V)
  have hμ_univ : μ Set.univ = 1 :=
    (LuriaProductCubeMeasureNormalization (V := V)).1
  haveI : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  have hcoord : ∀ u : V, Measurable fun ω : LuriaProductCube V => ω.1 u := by
    intro u
    exact (measurable_pi_apply u).comp measurable_subtype_coe
  have hmeas_event : ∀ B : LuriaProductCube V → Prop,
      LuriaProductCubeFiniteComparisonEvent B →
        MeasurableSet {ω : LuriaProductCube V | B ω} := by
    intro B hB
    induction hB with
    | whole =>
        simp
    | priority_lt_priority u v =>
        simpa using measurableSet_lt (hcoord u) (hcoord v)
    | priority_eq_priority u v =>
        simpa using measurableSet_eq_fun (hcoord u) (hcoord v)
    | priority_lt_const u c =>
        simpa using measurableSet_lt (hcoord u) measurable_const
    | const_lt_priority u c =>
        simpa using measurableSet_lt measurable_const (hcoord u)
    | compl B hB ih =>
        simpa [Set.compl_setOf] using ih.compl
    | inter B D hB hD ihB ihD =>
        simpa [Set.setOf_and] using ihB.inter ihD
    | union B D hB hD ihB ihD =>
        simpa [Set.setOf_or] using ihB.union ihD
  have hIntegrable_indicator : ∀ (B : LuriaProductCube V → Prop) [DecidablePred B],
      LuriaProductCubeFiniteComparisonEvent B →
        Integrable (fun ω => if B ω then (1 : ℝ) else 0) μ := by
    intro B hdec hB
    have hset : MeasurableSet {ω : LuriaProductCube V | B ω} := hmeas_event B hB
    have hconst : Integrable (fun _ : LuriaProductCube V => (1 : ℝ)) μ := integrable_const 1
    have hind : Integrable (({ω : LuriaProductCube V | B ω}).indicator
        (fun _ : LuriaProductCube V => (1 : ℝ))) μ :=
      hconst.indicator hset
    refine hind.congr ?_
    filter_upwards with ω
    simp [Set.indicator]
  have hIntegrable_bounded : ∀ G : LuriaProductCube V → ℝ,
      LuriaProductCubeBoundedFiniteComparison.{u, w} G → Integrable G μ := by
    intro G hG
    induction hG with
    | const c =>
        exact integrable_const c
    | indicator B hB =>
        exact hIntegrable_indicator B hB
    | finite_linear_combination ι c B hB =>
        refine integrable_finset_sum Finset.univ ?_
        intro i hi
        have hi_int : Integrable (fun ω : LuriaProductCube V =>
            if B i ω then (1 : ℝ) else 0) μ :=
          hIntegrable_indicator (B i) (hB i)
        simpa [mul_comm, mul_left_comm, mul_assoc] using hi_int.const_mul (c i)
  exact ⟨hIntegrable_bounded, hmeas_event⟩

end EntropyMethodsFormalization
