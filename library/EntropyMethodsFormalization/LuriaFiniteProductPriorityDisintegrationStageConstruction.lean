import EntropyMethodsFormalization.LuriaFiniteProductPriorityDisintegrationStage
import EntropyMethodsFormalization.LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityDisintegrationStageConstruction]
theorem LuriaFiniteProductPriorityDisintegrationStageConstruction {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    Nonempty (LuriaFiniteProductPriorityDisintegrationStage.{u, u, w, w} matchingEdge) := by
-- BODY
  classical
  obtain ⟨stage, _hProductCube⟩ :=
    LuriaFiniteProductPriorityDirectProductCubeDisintegrationStageConstruction.{u, w}
      (V := V) matchingEdge
  exact ⟨stage⟩

end EntropyMethodsFormalization
