import Tablet.LuriaProductCubeMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

universe u

-- [TABLET NODE: LuriaProductCubeUnconditionalExpectation]
noncomputable def LuriaProductCubeUnconditionalExpectation {V : Type u}
    [Fintype V] [DecidableEq V] (G : LuriaProductCube V → ℝ) : ℝ :=
-- BODY
  ∫ ω, G ω ∂(LuriaProductCubeMeasure (V := V))
