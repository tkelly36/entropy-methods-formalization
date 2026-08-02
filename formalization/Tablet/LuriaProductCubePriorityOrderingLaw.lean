import Tablet.LuriaProductCubePriorityOrdering
import Tablet.LuriaProductCubePriorityOrderingLawExists
import Mathlib.Data.Fintype.Perm

universe u

-- [TABLET NODE: LuriaProductCubePriorityOrderingLaw]
noncomputable def LuriaProductCubePriorityOrderingLaw {V : Type u}
    [Fintype V] [DecidableEq V] :
    FiniteProbabilityLaw (V ≃ Fin (Fintype.card V)) :=
-- BODY
  Classical.choose (LuriaProductCubePriorityOrderingLawExists (V := V))
