import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrderingStrictPriority]
theorem LuriaProductCubePriorityOrderingStrictPriority {V : Type u}
    [Fintype V] [DecidableEq V] (ω : LuriaProductCube V) {u v : V}
    (hstrict : ω.1 v < ω.1 u) :
    ((LuriaProductCubePriorityOrdering ω) u).val <
      ((LuriaProductCubePriorityOrdering ω) v).val := by
-- BODY
  classical
  let base : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → (ℝ ×ₗ Fin (Fintype.card V)) := fun v =>
    toLex (-ω.1 v, base v)
  letI : LinearOrder V := LinearOrder.lift' key (by
    intro a b h
    have hpair : (-ω.1 a, base a) = (-ω.1 b, base b) := by
      simpa [key] using congrArg ofLex h
    exact base.injective (congrArg Prod.snd hpair))
  unfold LuriaProductCubePriorityOrdering
  dsimp [base, key]
  have huv : u < v := by
    change key u < key v
    rw [Prod.Lex.toLex_lt_toLex]
    left
    linarith
  let sorted : List V := (Finset.univ : Finset V).sort (· ≤ ·)
  have hmem : ∀ x : V, x ∈ sorted := by
    intro x
    dsimp [sorted]
    exact (Finset.mem_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))).2
      (Finset.mem_univ x)
  have hpair : sorted.Pairwise (· ≤ ·) := by
    dsimp [sorted]
    exact Finset.pairwise_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))
  by_contra hnot
  have hleIdx : sorted.idxOf v ≤ sorted.idxOf u := Nat.le_of_not_gt hnot
  have hvlt : sorted.idxOf v < sorted.length := List.idxOf_lt_length_iff.2 (hmem v)
  have hult : sorted.idxOf u < sorted.length := List.idxOf_lt_length_iff.2 (hmem u)
  have hrel : sorted.get ⟨sorted.idxOf v, hvlt⟩ ≤
      sorted.get ⟨sorted.idxOf u, hult⟩ := by
    exact hpair.rel_get_of_le (a := ⟨sorted.idxOf v, hvlt⟩)
      (b := ⟨sorted.idxOf u, hult⟩) hleIdx
  have hgetv : sorted.get ⟨sorted.idxOf v, hvlt⟩ = v := by
    exact List.idxOf_get (l := sorted) (a := v) hvlt
  have hgetu : sorted.get ⟨sorted.idxOf u, hult⟩ = u := by
    exact List.idxOf_get (l := sorted) (a := u) hult
  have hvleu : v ≤ u := by
    simpa [hgetv, hgetu] using hrel
  exact (not_le_of_gt huv) hvleu

end EntropyMethodsFormalization
