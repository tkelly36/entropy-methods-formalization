import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Prod.Lex

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrderingCellSupport]
theorem LuriaProductCubePriorityOrderingCellSupport {V : Type u}
    [Fintype V] [DecidableEq V] (ρ : V ≃ Fin (Fintype.card V)) :
    ∃ B : LuriaProductCube V → Prop,
      LuriaProductCubeFiniteComparisonEvent B ∧
        ∀ ω : LuriaProductCube V,
          (B ω ↔ LuriaProductCubePriorityOrdering ω = ρ) := by
-- BODY
  classical
  let base : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pairRel : Fin (Fintype.card V) → Fin (Fintype.card V) → LuriaProductCube V → Prop := fun i j ω =>
    let key : V → (ℝ ×ₗ Fin (Fintype.card V)) := fun v => toLex (-ω.1 v, base v)
    key (ρ.symm i) ≤ key (ρ.symm j)
  let pairSet : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)) := Finset.univ.filter (fun p => p.1 ≤ p.2)
  refine ⟨fun ω => ∀ p ∈ pairSet, pairRel p.1 p.2 ω, ?_, ?_⟩
  · have hPairEvent : ∀ p : Fin (Fintype.card V) × Fin (Fintype.card V),
        LuriaProductCubeFiniteComparisonEvent (V := V) (pairRel p.1 p.2) := by
      intro p
      let a : V := ρ.symm p.1
      let b : V := ρ.symm p.2
      by_cases htie : base a ≤ base b
      · have h :
            LuriaProductCubeFiniteComparisonEvent (V := V)
              (fun ω : LuriaProductCube V => ω.1 b < ω.1 a ∨ ω.1 a = ω.1 b) :=
          LuriaProductCubeFiniteComparisonEvent.union
            (fun ω : LuriaProductCube V => ω.1 b < ω.1 a)
            (fun ω : LuriaProductCube V => ω.1 a = ω.1 b)
            (LuriaProductCubeFiniteComparisonEvent.priority_lt_priority b a)
            (LuriaProductCubeFiniteComparisonEvent.priority_eq_priority a b)
        simpa [pairRel, a, b, base, Prod.Lex.toLex_le_toLex, htie] using h
      · have h :
            LuriaProductCubeFiniteComparisonEvent (V := V)
              (fun ω : LuriaProductCube V => ω.1 b < ω.1 a) :=
          LuriaProductCubeFiniteComparisonEvent.priority_lt_priority b a
        simpa [pairRel, a, b, base, Prod.Lex.toLex_le_toLex, htie] using h
    have hFiniteForall : ∀ s : Finset (Fin (Fintype.card V) × Fin (Fintype.card V)),
        LuriaProductCubeFiniteComparisonEvent (V := V)
          (fun ω : LuriaProductCube V => ∀ p ∈ s, pairRel p.1 p.2 ω) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          simpa using (LuriaProductCubeFiniteComparisonEvent.whole (V := V))
      | insert p s hp ih =>
          have hInter :
              LuriaProductCubeFiniteComparisonEvent (V := V)
                (fun ω : LuriaProductCube V =>
                  pairRel p.1 p.2 ω ∧ ∀ q ∈ s, pairRel q.1 q.2 ω) :=
            LuriaProductCubeFiniteComparisonEvent.inter
              (pairRel p.1 p.2)
              (fun ω : LuriaProductCube V => ∀ q ∈ s, pairRel q.1 q.2 ω)
              (hPairEvent p) ih
          simpa [Finset.forall_mem_insert, hp] using hInter
    exact hFiniteForall pairSet
  · intro ω
    let key : V → (ℝ ×ₗ Fin (Fintype.card V)) := fun v => toLex (-ω.1 v, base v)
    letI : LinearOrder V := LinearOrder.lift' key (by
      intro a b h
      have hpair : (-ω.1 a, base a) = (-ω.1 b, base b) := by
        simpa [key] using congrArg ofLex h
      exact base.injective (congrArg Prod.snd hpair))
    let sorted : List V := (Finset.univ : Finset V).sort (· ≤ ·)
    constructor
    · intro hB
      have hpair : ∀ i j : Fin (Fintype.card V), i ≤ j → key (ρ.symm i) ≤ key (ρ.symm j) := by
        intro i j hij
        exact hB (i, j) (by simp [pairSet, hij])
      have hsorted_sorted : sorted.SortedLE := by
        exact List.Pairwise.sortedLE
          (Finset.pairwise_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·)))
      have hcand_sorted : (List.ofFn ρ.symm).SortedLE := by
        rw [List.sortedLE_iff_monotone_get]
        intro i j hij
        simpa [key, List.get_ofFn] using
          hpair (Fin.cast (by simp) i) (Fin.cast (by simp) j) (by simpa using hij)
      have hsorted_lt : sorted.SortedLT := by
        exact hsorted_sorted.sortedLT_of_nodup
          (by
            dsimp [sorted]
            exact Finset.sort_nodup (s := (Finset.univ : Finset V)) (r := (· ≤ ·)))
      have hcand_lt : (List.ofFn ρ.symm).SortedLT := by
        exact hcand_sorted.sortedLT_of_nodup
          (List.nodup_ofFn_ofInjective ρ.symm.injective)
      have hmem : ∀ a : V, a ∈ sorted ↔ a ∈ List.ofFn ρ.symm := by
        intro a
        dsimp [sorted]
        constructor
        · intro ha
          rw [List.mem_ofFn]
          exact ⟨ρ a, by simp⟩
        · intro ha
          exact (Finset.mem_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))).2
            (Finset.mem_univ a)
      have hsorted_eq : sorted = List.ofFn ρ.symm :=
        hsorted_lt.eq_of_mem_iff hcand_lt hmem
      ext v
      unfold LuriaProductCubePriorityOrdering
      dsimp [base, key]
      change List.idxOf v sorted = (ρ v).val
      rw [hsorted_eq]
      have hnodup : (List.ofFn ρ.symm).Nodup :=
        List.nodup_ofFn_ofInjective ρ.symm.injective
      have hidx := List.Nodup.idxOf_getElem hnodup (ρ v).val (by simp)
      simpa [List.getElem_ofFn] using hidx
    · intro horder p hp
      have hp_le : p.1 ≤ p.2 := by
        simpa [pairSet] using hp
      have hidx : ∀ x : V, List.idxOf x sorted = (ρ x).val := by
        intro x
        have hmap : (LuriaProductCubePriorityOrdering ω) x = ρ x := by
          rw [horder]
        unfold LuriaProductCubePriorityOrdering at hmap
        dsimp [base, key, sorted] at hmap
        exact Fin.ext_iff.mp hmap
      have hmem : ∀ x : V, x ∈ sorted := by
        intro x
        dsimp [sorted]
        exact (Finset.mem_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))).2
          (Finset.mem_univ x)
      have hpairwise : sorted.Pairwise (· ≤ ·) := by
        dsimp [sorted]
        exact Finset.pairwise_sort (s := (Finset.univ : Finset V)) (r := (· ≤ ·))
      let a : V := ρ.symm p.1
      let b : V := ρ.symm p.2
      have ha_lt : List.idxOf a sorted < sorted.length :=
        List.idxOf_lt_length_iff.2 (hmem a)
      have hb_lt : List.idxOf b sorted < sorted.length :=
        List.idxOf_lt_length_iff.2 (hmem b)
      have hidx_le : List.idxOf a sorted ≤ List.idxOf b sorted := by
        simpa [a, b, hidx] using hp_le
      have hrel : sorted.get ⟨List.idxOf a sorted, ha_lt⟩ ≤
          sorted.get ⟨List.idxOf b sorted, hb_lt⟩ :=
        hpairwise.rel_get_of_le (a := ⟨List.idxOf a sorted, ha_lt⟩)
          (b := ⟨List.idxOf b sorted, hb_lt⟩) hidx_le
      have hgeta : sorted.get ⟨List.idxOf a sorted, ha_lt⟩ = a :=
        List.idxOf_get (l := sorted) (a := a) ha_lt
      have hgetb : sorted.get ⟨List.idxOf b sorted, hb_lt⟩ = b :=
        List.idxOf_get (l := sorted) (a := b) hb_lt
      simpa [pairRel, key, a, b] using hrel

end EntropyMethodsFormalization
