import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeCoordinateDisintegration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

universe u

open MeasureTheory
open scoped intervalIntegral

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityTieExpectationZero]
theorem LuriaProductCubePriorityTieExpectationZero {V : Type u}
    [Fintype V] [DecidableEq V] {u v : V} (huv : u ≠ v) :
    LuriaProductCubeUnconditionalExpectation (V := V)
      (fun ω => if ω.1 u = ω.1 v then (1 : ℝ) else 0) = 0 := by
-- BODY
  classical
  let G : LuriaProductCube V → ℝ :=
    fun ω => if ω.1 u = ω.1 v then (1 : ℝ) else 0
  have hG : LuriaProductCubeBoundedFiniteComparison.{u, u} G := by
    simpa [G] using
      (LuriaProductCubeBoundedFiniteComparison.indicator
        (V := V) (B := fun ω : LuriaProductCube V => ω.1 u = ω.1 v)
        (LuriaProductCubeFiniteComparisonEvent.priority_eq_priority u v))
  have hdis := LuriaProductCubeCoordinateDisintegration (V := V) u G hG
  change LuriaProductCubeUnconditionalExpectation (V := V) G = 0
  rw [hdis]
  have hcond_zero :
      (fun t : ℝ => LuriaProductCubeConditionalExpectation u t G) = fun _ => 0 := by
    funext t
    rw [LuriaProductCubeConditionalExpectation]
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · rw [dif_pos ht]
      let μ : Measure (LuriaProductCube V) := LuriaProductCubeMeasure (V := V)
      have hslice : μ {η : LuriaProductCube V | η.1 v = t} = 0 := by
        dsimp [μ]
        let C : Set (V → ℝ) := {α | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1}
        have hC : MeasurableSet C := by
          rw [show C = ⋂ a : V, (fun α : V → ℝ => α a) ⁻¹' Set.Icc (0 : ℝ) 1 by
            ext α
            simp [C, Set.mem_Icc]]
          exact MeasurableSet.iInter fun a : V =>
            (measurable_pi_apply a)
              (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
        have himg :
            MeasurableSet (Subtype.val '' ({ω : LuriaProductCube V | ω.1 v = t})) := by
          exact (MeasurableEmbedding.subtype_coe hC).measurableSet_image' (by
            exact measurableSet_eq_fun
              ((measurable_pi_apply v).comp measurable_subtype_coe) measurable_const)
        rw [LuriaProductCubeMeasure]
        rw [Measure.comap_apply Subtype.val Subtype.coe_injective]
        · rw [Measure.restrict_apply himg]
          apply measure_mono_null
            (s := (Subtype.val '' {ω : LuriaProductCube V | ω.1 v = t}) ∩ C)
            (t := {α : V → ℝ | α v = t})
          · intro α hα
            rcases hα.1 with ⟨ω, hω, rfl⟩
            exact hω
          · rw [volume_pi]
            exact Measure.pi_hyperplane (fun _ : V => (volume : Measure ℝ)) v t
        · exact fun s hs => (MeasurableEmbedding.subtype_coe hC).measurableSet_image' hs
        · exact measurableSet_eq_fun
            ((measurable_pi_apply v).comp measurable_subtype_coe) measurable_const
      have hae : ∀ᵐ η ∂μ, η.1 v ≠ t := by
        simpa [Set.compl_setOf] using (compl_mem_ae_iff.2 hslice)
      apply integral_eq_zero_of_ae
      filter_upwards [hae] with η hη
      simp [G, Function.update, huv.symm, hη.symm]
    · rw [dif_neg ht]
  rw [hcond_zero]
  simp

end EntropyMethodsFormalization
