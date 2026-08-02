import EntropyMethodsFormalization.LuriaProductCubeUnconditionalExpectation
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeMeasureNormalization]
theorem LuriaProductCubeMeasureNormalization {V : Type u} [Fintype V]
    [DecidableEq V] :
    LuriaProductCubeMeasure (V := V) Set.univ = 1 ∧
    LuriaProductCubeUnconditionalExpectation (V := V) (fun _ => (1 : ℝ)) = 1 := by
-- BODY
  classical
  let box : Set (V → ℝ) := {α : V → ℝ | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1}
  have hboxIcc : box = Set.Icc (fun _ : V => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext α
    simp only [box, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
    constructor
    · intro h
      exact ⟨fun i => (h i).1, fun i => (h i).2⟩
    · rintro ⟨h0, h1⟩ i
      exact ⟨h0 i, h1 i⟩
  have hbox_meas : MeasurableSet box := by
    rw [hboxIcc]
    exact measurableSet_Icc
  have hme : MeasurableEmbedding (Subtype.val : LuriaProductCube V → (V → ℝ)) := by
    dsimp [LuriaProductCube]
    exact MeasurableEmbedding.subtype_coe hbox_meas
  have hmass : LuriaProductCubeMeasure (V := V) Set.univ = 1 := by
    rw [LuriaProductCubeMeasure]
    calc
      MeasureTheory.Measure.comap Subtype.val
            (MeasureTheory.Measure.restrict MeasureTheory.volume box) Set.univ =
          (MeasureTheory.Measure.restrict MeasureTheory.volume box)
            (Subtype.val '' (Set.univ : Set (LuriaProductCube V))) := by
        exact hme.comap_apply _ _
      _ = MeasureTheory.volume box := by
        simp [box, LuriaProductCube, hbox_meas]
      _ = 1 := by
        rw [hboxIcc, Real.volume_Icc_pi]
        simp
  refine ⟨hmass, ?_⟩
  rw [LuriaProductCubeUnconditionalExpectation]
  rw [MeasureTheory.integral_const]
  simp [MeasureTheory.measureReal_def, hmass]

end EntropyMethodsFormalization
