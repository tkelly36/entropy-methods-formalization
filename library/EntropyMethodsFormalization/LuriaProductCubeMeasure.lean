import EntropyMethodsFormalization.LuriaProductCube
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Constructions.Pi

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeMeasure]
noncomputable def LuriaProductCubeMeasure {V : Type u} [Fintype V]
    [DecidableEq V] : MeasureTheory.Measure (LuriaProductCube V) :=
-- BODY
  MeasureTheory.Measure.comap Subtype.val
    ((MeasureTheory.volume : MeasureTheory.Measure (V → ℝ)).restrict
      {α : V → ℝ | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1})

end EntropyMethodsFormalization
