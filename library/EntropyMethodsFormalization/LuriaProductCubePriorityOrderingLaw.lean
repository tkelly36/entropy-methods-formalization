import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLawExists
import Mathlib.Data.Fintype.Perm

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrderingLaw]
noncomputable def LuriaProductCubePriorityOrderingLaw {V : Type u}
    [Fintype V] [DecidableEq V] :
    FiniteProbabilityLaw (V ≃ Fin (Fintype.card V)) :=
-- BODY
  Classical.choose (LuriaProductCubePriorityOrderingLawExists (V := V))

end EntropyMethodsFormalization
