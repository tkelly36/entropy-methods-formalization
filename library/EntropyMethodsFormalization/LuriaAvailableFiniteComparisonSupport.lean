import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaBadEdgesThrough
import EntropyMethodsFormalization.LuriaFiniteProductPriorityCalculus

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableFiniteComparisonSupport]
theorem LuriaAvailableFiniteComparisonSupport {V : Type*} [Fintype V]
    [DecidableEq V] {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    (available : LuriaAvailableEdges H X)
    (calculus : LuriaFiniteProductPriorityCalculus available.matchingEdge) :
    (∀ v : V,
      calculus.eventFiniteComparison
        (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)) ∧
    (∀ (v : V) (f : Finset V),
      calculus.eventFiniteComparison
        (fun ω => f ∈ available.availableEdges (calculus.priority ω) v)) ∧
    (∀ v : V,
      calculus.boundedFiniteComparison
        (fun ω => (available.availableCount (calculus.priority ω) v : ℝ))) ∧
    (∀ v : V,
      calculus.boundedFiniteComparison
        (fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ))) := by
-- BODY
  classical
  have event_true : ∀ v : V,
      calculus.eventFiniteComparison (fun _ : calculus.PrioritySample => True) := by
    intro v
    let B : calculus.PrioritySample → Prop := fun ω => calculus.priority ω v < calculus.priority ω v
    have hB : calculus.eventFiniteComparison B := by
      simpa [B] using calculus.event_priority_lt_priority v v
    have hU := calculus.event_union B (fun ω => ¬ B ω) hB (calculus.event_compl B hB)
    convert hU using 1
    funext ω
    simp [B]
  have event_false : ∀ v : V,
      calculus.eventFiniteComparison (fun _ : calculus.PrioritySample => False) := by
    intro v
    have h := calculus.event_compl (fun _ : calculus.PrioritySample => True) (event_true v)
    convert h using 1
    funext ω
    simp
  have lower_event : ∀ (v : V) (s : Finset V),
      calculus.eventFiniteComparison
        (fun ω => ∀ u ∈ s, calculus.priority ω u < calculus.priority ω v) := by
    intro v s
    refine Finset.induction_on s ?base ?step
    · simpa using event_true v
    · intro a s ha ih
      have hA := calculus.event_priority_lt_priority a v
      have hI := calculus.event_inter
        (fun ω => calculus.priority ω a < calculus.priority ω v)
        (fun ω => ∀ u ∈ s, calculus.priority ω u < calculus.priority ω v) hA ih
      convert hI using 1
      funext ω
      simp [Finset.mem_insert, forall_eq_or_imp]
  have lower_except_event : ∀ (v : V) (s : Finset V),
      calculus.eventFiniteComparison
        (fun ω => ∀ u ∈ s, u ≠ v → calculus.priority ω u < calculus.priority ω v) := by
    intro v s
    have h := lower_event v (s.erase v)
    convert h using 1
    funext ω
    apply propext
    constructor
    · intro hAll u hu
      have hpair : u ≠ v ∧ u ∈ s := by
        simpa [Finset.mem_erase] using hu
      exact hAll u hpair.2 hpair.1
    · intro hAll u hu hne
      exact hAll u (by simp [Finset.mem_erase, hu, hne])
  have first_event : ∀ v : V,
      calculus.eventFiniteComparison
        (fun ω => available.firstInMatchingEdge (calculus.priority ω) v) := by
    intro v
    have h := lower_except_event v (available.matchingEdge v)
    convert h using 1
    funext ω
    exact propext (available.firstInMatchingEdge_iff (calculus.priority ω) v)
  have nested_event : ∀ (v : V) (f : Finset V),
      calculus.eventFiniteComparison
        (fun ω =>
          ∀ w ∈ f, w ≠ v →
            ∀ u ∈ available.matchingEdge w,
              calculus.priority ω u < calculus.priority ω v) := by
    intro v f
    refine Finset.induction_on f ?nested_base ?nested_step
    · simpa using event_true v
    · intro a s ha ih
      by_cases hav : a = v
      · convert ih using 1
        funext ω
        apply propext
        constructor
        · intro hAll w hw hne
          exact hAll w (by simp [Finset.mem_insert, hw]) hne
        · intro hAll w hw hne
          have hw' : w ∈ s := by
            have : w ≠ a := by
              intro hwa
              exact hne (by simpa [hwa] using hav)
            simpa [Finset.mem_insert, this] using hw
          exact hAll w hw' hne
      · have hA := lower_event v (available.matchingEdge a)
        have hI := calculus.event_inter
          (fun ω => ∀ u ∈ available.matchingEdge a,
            calculus.priority ω u < calculus.priority ω v)
          (fun ω => ∀ w ∈ s, w ≠ v →
            ∀ u ∈ available.matchingEdge w,
              calculus.priority ω u < calculus.priority ω v) hA ih
        convert hI using 1
        funext ω
        apply propext
        constructor
        · intro hAll
          constructor
          · intro u hu
            exact hAll a (by simp [Finset.mem_insert]) hav u hu
          · intro w hw hne u hu
            exact hAll w (by simp [Finset.mem_insert, hw]) hne u hu
        · rintro ⟨haAll, hsAll⟩ w hw hne u hu
          rcases (by simpa [Finset.mem_insert] using hw : w = a ∨ w ∈ s) with rfl | hws
          · exact haAll u hu
          · exact hsAll w hws hne u hu
  have available_event : ∀ (v : V) (f : Finset V),
      calculus.eventFiniteComparison
        (fun ω => f ∈ available.availableEdges (calculus.priority ω) v) := by
    intro v f
    by_cases hfE : f ∈ H.edges
    · by_cases hvf : v ∈ f
      · by_cases hfm : f = available.matchingEdge v
        · have h := first_event v
          convert h using 1
          funext ω
          apply propext
          constructor
          · intro hfAvail
            exact (available.availableEdges_spec (calculus.priority ω) v f).mp hfAvail |>.2.2.1
          · intro hfirst
            exact (available.availableEdges_spec (calculus.priority ω) v f).mpr
              ⟨hfE, hvf, hfirst, Or.inl hfm⟩
        · have hAlt := nested_event v f
          have hBadOrAlt : calculus.eventFiniteComparison
              (fun ω => f ∈ LuriaBadEdgesThrough H X v ∨
                ∀ w ∈ f, w ≠ v →
                  ∀ u ∈ available.matchingEdge w,
                    calculus.priority ω u < calculus.priority ω v) := by
            by_cases hbad : f ∈ LuriaBadEdgesThrough H X v
            · have hTrue := event_true v
              convert hTrue using 1
              funext ω
              simp [hbad]
            · have hFalse : calculus.eventFiniteComparison
                  (fun _ : calculus.PrioritySample =>
                    f ∈ LuriaBadEdgesThrough H X v) := by
                convert event_false v using 1
                funext ω
                simp [hbad]
              exact calculus.event_union
                (fun _ : calculus.PrioritySample =>
                  f ∈ LuriaBadEdgesThrough H X v)
                (fun ω => ∀ w ∈ f, w ≠ v →
                  ∀ u ∈ available.matchingEdge w,
                    calculus.priority ω u < calculus.priority ω v)
                hFalse hAlt
          have hUnion := calculus.event_union
            (fun _ : calculus.PrioritySample => f = available.matchingEdge v)
            (fun ω => f ∈ LuriaBadEdgesThrough H X v ∨
              ∀ w ∈ f, w ≠ v →
                ∀ u ∈ available.matchingEdge w,
                  calculus.priority ω u < calculus.priority ω v)
            (by
              have hfFalse : calculus.eventFiniteComparison
                  (fun _ : calculus.PrioritySample => False) := event_false v
              convert hfFalse using 1
              funext ω
              simp [hfm])
            hBadOrAlt
          have hBoth := calculus.event_inter
            (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)
            (fun ω => f = available.matchingEdge v ∨
              f ∈ LuriaBadEdgesThrough H X v ∨
              ∀ w ∈ f, w ≠ v →
                ∀ u ∈ available.matchingEdge w,
                  calculus.priority ω u < calculus.priority ω v)
            (first_event v) hUnion
          convert hBoth using 1
          funext ω
          apply propext
          constructor
          · intro hfAvail
            have hs := (available.availableEdges_spec (calculus.priority ω) v f).mp hfAvail
            exact ⟨hs.2.2.1, hs.2.2.2⟩
          · rintro ⟨hfirst, halt⟩
            exact (available.availableEdges_spec (calculus.priority ω) v f).mpr
              ⟨hfE, hvf, hfirst, halt⟩
      · have h := event_false v
        convert h using 1
        funext ω
        apply propext
        constructor
        · intro hfAvail
          exact False.elim (hvf ((available.availableEdges_spec (calculus.priority ω) v f).mp hfAvail).2.1)
        · intro hfalse
          exact False.elim hfalse
    · have h := event_false v
      convert h using 1
      funext ω
      apply propext
      constructor
      · intro hfAvail
        exact False.elim (hfE ((available.availableEdges_spec (calculus.priority ω) v f).mp hfAvail).1)
      · intro hfalse
        exact False.elim hfalse
  have available_eq_event : ∀ (v : V) (S : Finset (Finset V)),
      calculus.eventFiniteComparison
        (fun ω => available.availableEdges (calculus.priority ω) v = S) := by
    intro v S
    have mem_iff_event : ∀ f : Finset V,
        calculus.eventFiniteComparison
          (fun ω => (f ∈ available.availableEdges (calculus.priority ω) v ↔ f ∈ S)) := by
      intro f
      by_cases hfS : f ∈ S
      · have h := available_event v f
        convert h using 1
        funext ω
        apply propext
        simp [hfS]
      · have h := calculus.event_compl
          (fun ω => f ∈ available.availableEdges (calculus.priority ω) v)
          (available_event v f)
        convert h using 1
        funext ω
        apply propext
        simp [hfS]
    have all_mem_event : ∀ t : Finset (Finset V),
        calculus.eventFiniteComparison
          (fun ω => ∀ f ∈ t,
            (f ∈ available.availableEdges (calculus.priority ω) v ↔ f ∈ S)) := by
      intro t
      refine Finset.induction_on t ?eq_base ?eq_step
      · simpa using event_true v
      · intro a t ha ih
        have hI := calculus.event_inter
          (fun ω => (a ∈ available.availableEdges (calculus.priority ω) v ↔ a ∈ S))
          (fun ω => ∀ f ∈ t,
            (f ∈ available.availableEdges (calculus.priority ω) v ↔ f ∈ S))
          (mem_iff_event a) ih
        convert hI using 1
        funext ω
        apply propext
        constructor
        · intro hAll
          constructor
          · exact hAll a (by simp)
          · intro f hf
            exact hAll f (by simp [Finset.mem_insert, hf])
        · rintro ⟨haIff, htIff⟩ f hf
          rcases (by simpa [Finset.mem_insert] using hf : f = a ∨ f ∈ t) with rfl | hft
          · exact haIff
          · exact htIff f hft
    have h := all_mem_event (Finset.univ : Finset (Finset V))
    convert h using 1
    funext ω
    apply propext
    constructor
    · intro hEq f hf
      rw [hEq]
    · intro hAll
      ext f
      exact hAll f (Finset.mem_univ f)
  have partition_bounded :
      ∀ (v : V) (c : Finset (Finset V) → ℝ),
        calculus.boundedFiniteComparison
          (fun ω =>
            (Finset.univ : Finset (Finset (Finset V))).sum
              (fun S =>
                c S *
                  if (¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                      (available.firstInMatchingEdge (calculus.priority ω) v ∧
                        available.availableEdges (calculus.priority ω) v = S)
                  then (1 : ℝ) else 0)) := by
    intro v c
    refine calculus.bounded_finset_edge_set_linear_combination c
      (fun S ω =>
        (¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
          (available.firstInMatchingEdge (calculus.priority ω) v ∧
            available.availableEdges (calculus.priority ω) v = S)) ?_
    intro S
    have hNotFirst := calculus.event_compl
      (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)
      (first_event v)
    have hFirstAndSet := calculus.event_inter
      (fun ω => available.firstInMatchingEdge (calculus.priority ω) v)
      (fun ω => available.availableEdges (calculus.priority ω) v = S)
      (first_event v) (available_eq_event v S)
    by_cases hS : S = ∅
    · have hLeft : calculus.eventFiniteComparison
          (fun ω => ¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) := by
        convert hNotFirst using 1
        funext ω
        simp [hS]
      exact calculus.event_union
        (fun ω => ¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅)
        (fun ω => available.firstInMatchingEdge (calculus.priority ω) v ∧
          available.availableEdges (calculus.priority ω) v = S)
        hLeft hFirstAndSet
    · have hLeft : calculus.eventFiniteComparison
          (fun ω => ¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) := by
        convert event_false v using 1
        funext ω
        simp [hS]
      exact calculus.event_union
        (fun ω => ¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅)
        (fun ω => available.firstInMatchingEdge (calculus.priority ω) v ∧
          available.availableEdges (calculus.priority ω) v = S)
        hLeft hFirstAndSet
  have partition_sum_eq :
      ∀ (v : V) (c : Finset (Finset V) → ℝ)
        (ω : calculus.PrioritySample),
        (Finset.univ : Finset (Finset (Finset V))).sum
            (fun S =>
              c S *
                if (¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                    (available.firstInMatchingEdge (calculus.priority ω) v ∧
                      available.availableEdges (calculus.priority ω) v = S)
                then (1 : ℝ) else 0) =
          if available.firstInMatchingEdge (calculus.priority ω) v
          then c (available.availableEdges (calculus.priority ω) v)
          else c ∅ := by
    intro v c ω
    by_cases hfirst : available.firstInMatchingEdge (calculus.priority ω) v
    · have hsingle := Finset.sum_eq_single
        (available.availableEdges (calculus.priority ω) v)
        (fun S _ hS => by
          have hnot :
              ¬ ((¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                (available.firstInMatchingEdge (calculus.priority ω) v ∧
                  available.availableEdges (calculus.priority ω) v = S)) := by
            rintro (⟨hnfirst, _⟩ | ⟨_, hEq⟩)
            · exact hnfirst hfirst
            · exact hS hEq.symm
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Finset (Finset V))))
        (f := fun S =>
          c S *
            if (¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                (available.firstInMatchingEdge (calculus.priority ω) v ∧
                  available.availableEdges (calculus.priority ω) v = S)
            then (1 : ℝ) else 0)
      simp [hfirst] at hsingle ⊢
    · have hsingle := Finset.sum_eq_single (∅ : Finset (Finset V))
        (fun S _ hS => by
          have hnot :
              ¬ ((¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                (available.firstInMatchingEdge (calculus.priority ω) v ∧
                  available.availableEdges (calculus.priority ω) v = S)) := by
            rintro (⟨_, hEq⟩ | ⟨hfirst', _⟩)
            · exact hS hEq
            · exact hfirst hfirst'
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Finset (Finset V))))
        (f := fun S =>
          c S *
            if (¬ available.firstInMatchingEdge (calculus.priority ω) v ∧ S = ∅) ∨
                (available.firstInMatchingEdge (calculus.priority ω) v ∧
                  available.availableEdges (calculus.priority ω) v = S)
            then (1 : ℝ) else 0)
      simp [hfirst] at hsingle ⊢
  have count_bounded : ∀ v : V,
      calculus.boundedFiniteComparison
        (fun ω => (available.availableCount (calculus.priority ω) v : ℝ)) := by
    intro v
    let c : Finset (Finset V) → ℝ := fun S => if S = ∅ then 1 else (S.card : ℝ)
    have h := partition_bounded v c
    convert h using 1
    funext ω
    rw [partition_sum_eq v c ω]
    by_cases hfirst : available.firstInMatchingEdge (calculus.priority ω) v
    · have hAne : available.availableEdges (calculus.priority ω) v ≠ ∅ := by
        intro hEmpty
        have hmem := available.matchingEdge_available_of_first (calculus.priority ω) v hfirst
        simp [hEmpty] at hmem
      simp [hfirst, c, hAne,
        available.availableCount_eq_card_of_first (calculus.priority ω) v hfirst]
    · simp [hfirst, c,
        available.availableCount_eq_one_of_not_first (calculus.priority ω) v hfirst]
  have log_bounded : ∀ v : V,
      calculus.boundedFiniteComparison
        (fun ω => Real.log (available.availableCount (calculus.priority ω) v : ℝ)) := by
    intro v
    let c : Finset (Finset V) → ℝ :=
      fun S => if S = ∅ then 0 else Real.log (S.card : ℝ)
    have h := partition_bounded v c
    convert h using 1
    funext ω
    rw [partition_sum_eq v c ω]
    by_cases hfirst : available.firstInMatchingEdge (calculus.priority ω) v
    · have hAne : available.availableEdges (calculus.priority ω) v ≠ ∅ := by
        intro hEmpty
        have hmem := available.matchingEdge_available_of_first (calculus.priority ω) v hfirst
        simp [hEmpty] at hmem
      simp [hfirst, c, hAne,
        available.availableCount_eq_card_of_first (calculus.priority ω) v hfirst]
    · simp [hfirst, c,
        available.availableCount_eq_one_of_not_first (calculus.priority ω) v hfirst]
  exact ⟨first_event, available_event, count_bounded, log_bounded⟩

end EntropyMethodsFormalization
