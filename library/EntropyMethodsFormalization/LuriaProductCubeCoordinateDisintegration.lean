import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeIndicatorCoordinateDisintegration
import EntropyMethodsFormalization.LuriaProductCubeCoordinateUpdateMeasurePreserving
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

universe u w

open MeasureTheory
open scoped intervalIntegral

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeCoordinateDisintegration]
theorem LuriaProductCubeCoordinateDisintegration {V : Type u} [Fintype V]
    [DecidableEq V] :
    ∀ (v : V) (G : LuriaProductCube V → ℝ),
      LuriaProductCubeBoundedFiniteComparison.{u, w} G →
        LuriaProductCubeUnconditionalExpectation G =
          ∫ t in (0 : ℝ)..1, LuriaProductCubeConditionalExpectation v t G := by
-- BODY
  classical
  intro v G hG
  let I : Set ℝ := Set.Icc (0 : ℝ) 1
  let μI : Measure I :=
    Measure.comap Subtype.val ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  let μ : Measure (LuriaProductCube V) := LuriaProductCubeMeasure (V := V)
  let upd : I × LuriaProductCube V → LuriaProductCube V :=
    fun p =>
      ⟨Function.update p.2.1 v p.1.1, by
        intro a
        by_cases ha : a = v
        · subst ha
          have hp : 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 := p.1.2
          simpa [Function.update] using hp
        · simpa [Function.update, ha] using p.2.2 a⟩
  have h_upd_meas : Measurable upd := by
    apply Measurable.subtype_mk
    exact measurable_pi_lambda _ fun a => by
      by_cases hav : a = v
      · subst hav
        simpa [upd, Function.update]
          using ((measurable_subtype_coe : Measurable (fun x : I => (x : ℝ))).comp
            (measurable_fst : Measurable (fun p : I × LuriaProductCube V => p.1)))
      · simpa [upd, Function.update, hav]
          using ((measurable_pi_apply a).comp
            ((measurable_subtype_coe :
                Measurable (fun x : LuriaProductCube V => (x : V → ℝ))).comp
              (measurable_snd : Measurable (fun p : I × LuriaProductCube V => p.2))))
  have hmap : Measure.map upd (μI.prod μ) = μ := by
    simpa [I, μI, μ, upd] using
      LuriaProductCubeCoordinateUpdateMeasurePreserving (V := V) v
  have hμ_univ : μ Set.univ = 1 := by
    simpa [μ] using (LuriaProductCubeMeasureNormalization (V := V)).1
  haveI : IsFiniteMeasure μ := ⟨by simp [hμ_univ]⟩
  have hG_int : Integrable G μ := by
    simpa [μ] using (LuriaProductCubeAnalyticFieldFacts.{u, w} (V := V)).1 G hG
  have hG_int_map : Integrable G (Measure.map upd (μI.prod μ)) := by
    simpa [hmap] using hG_int
  have hcomp_int : Integrable (fun p : I × LuriaProductCube V => G (upd p)) (μI.prod μ) :=
    hG_int_map.comp_measurable h_upd_meas
  have htransport :
      (∫ ω, G ω ∂μ) =
        ∫ p : I × LuriaProductCube V, G (upd p) ∂(μI.prod μ) := by
    calc
      (∫ ω, G ω ∂μ)
          = ∫ ω, G ω ∂Measure.map upd (μI.prod μ) := by rw [hmap]
      _ = ∫ p : I × LuriaProductCube V, G (upd p) ∂(μI.prod μ) :=
        integral_map h_upd_meas.aemeasurable hG_int_map.aestronglyMeasurable
  have hfubini :
      (∫ p : I × LuriaProductCube V, G (upd p) ∂(μI.prod μ)) =
        ∫ t : I, ∫ η : LuriaProductCube V, G (upd (t, η)) ∂μ ∂μI := by
    exact integral_prod (fun p : I × LuriaProductCube V => G (upd p)) hcomp_int
  have hsection :
      (fun t : I => ∫ η : LuriaProductCube V, G (upd (t, η)) ∂μ) =
        (fun t : I => LuriaProductCubeConditionalExpectation v t.1 G) := by
    funext t
    rw [LuriaProductCubeConditionalExpectation]
    have ht : 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 := by
      exact Set.mem_Icc.mp t.2
    rw [dif_pos ht]
  have hinterval :
      (∫ t : I, LuriaProductCubeConditionalExpectation v t.1 G ∂μI) =
        ∫ t in (0 : ℝ)..1, LuriaProductCubeConditionalExpectation v t G := by
    dsimp [μI, I]
    rw [integral_subtype_comap
      (μ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
      (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (fun t : ℝ => LuriaProductCubeConditionalExpectation v t G)]
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [← integral_Icc_eq_integral_Ioc (μ := (volume : Measure ℝ))]
    simp [Measure.restrict_restrict]
  have hmain :
      (∫ ω, G ω ∂μ) =
        ∫ t in (0 : ℝ)..1, LuriaProductCubeConditionalExpectation v t G := by
    calc
      (∫ ω, G ω ∂μ)
          = ∫ p : I × LuriaProductCube V, G (upd p) ∂(μI.prod μ) := htransport
      _ = ∫ t : I, ∫ η : LuriaProductCube V, G (upd (t, η)) ∂μ ∂μI := hfubini
      _ = ∫ t : I, LuriaProductCubeConditionalExpectation v t.1 G ∂μI := by
        rw [hsection]
      _ = ∫ t in (0 : ℝ)..1, LuriaProductCubeConditionalExpectation v t G := hinterval
  simpa [LuriaProductCubeUnconditionalExpectation, μ] using hmain

end EntropyMethodsFormalization
