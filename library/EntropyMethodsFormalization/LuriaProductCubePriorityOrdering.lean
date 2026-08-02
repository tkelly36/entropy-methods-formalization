import EntropyMethodsFormalization.LuriaProductCube
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrdering]
noncomputable def LuriaProductCubePriorityOrdering {V : Type u} [Fintype V]
    [DecidableEq V] (ω : LuriaProductCube V) : V ≃ Fin (Fintype.card V) :=
-- BODY
  let inst : Fintype V := inferInstance
  let base : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → (ℝ ×ₗ Fin (Fintype.card V)) := fun v =>
    toLex (-ω.1 v, base v)
  letI : LinearOrder V := LinearOrder.lift' key (by
    intro a b h
    have hpair : (-ω.1 a, base a) = (-ω.1 b, base b) := by
      simpa [key] using congrArg ofLex h
    exact base.injective (congrArg Prod.snd hpair))
  let sorted : List V := (Finset.univ : Finset V).sort (· ≤ ·)
  ((List.Nodup.getEquivOfForallMemList sorted
      (by
        dsimp [sorted]
        exact Finset.sort_nodup (s := (Finset.univ : Finset V)) (r := (· ≤ ·)))
      (by
        intro x
        dsimp [sorted]
        exact (Finset.mem_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))).2
          (Finset.mem_univ x))).symm).trans
    (Fin.castOrderIso (by
      dsimp [sorted]
      rw [Finset.length_sort, Finset.card_univ])).toEquiv

end EntropyMethodsFormalization
