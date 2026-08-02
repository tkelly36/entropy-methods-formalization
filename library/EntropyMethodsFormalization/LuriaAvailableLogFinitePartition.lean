import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableLogFinitePartition]
theorem LuriaAvailableLogFinitePartition {V : Type*} [Fintype V]
    [DecidableEq V] {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    {k d : ℕ} {huniform : HypergraphKUniform H k}
    {hregular : HypergraphDRegular H d}
    (available : LuriaAvailableEdges H X)
    (experiment :
      LuriaPriorityExperiment H X k d huniform hregular available) :
    ∃ B : V → Finset (Finset V) → experiment.PrioritySample → Prop,
      ∃ hBdec : ∀ v S, DecidablePred (B v S),
      (∀ v S, experiment.eventFiniteComparison (B v S)) ∧
        (∀ v S ω,
          B v S ω ↔
            (¬ available.firstInMatchingEdge (experiment.priority ω) v ∧
                S = ∅) ∨
              (available.firstInMatchingEdge (experiment.priority ω) v ∧
                available.availableEdges (experiment.priority ω) v = S)) ∧
        ∀ ω : experiment.PrioritySample,
          (Finset.univ : Finset V).sum
              (fun v =>
                Real.log
                  (available.availableCount (experiment.priority ω) v : ℝ)) =
            letI : ∀ v S, DecidablePred (B v S) := hBdec
            (Finset.univ : Finset V).sum
              (fun v =>
                (Finset.univ : Finset (Finset (Finset V))).sum
                  (fun S =>
                    (if S = ∅ then 0 else Real.log (S.card : ℝ)) *
                      if B v S ω then (1 : ℝ) else 0)) := by
-- BODY
  classical
  let B : V → Finset (Finset V) → experiment.PrioritySample → Prop :=
    fun v S ω =>
      (¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅) ∨
        (available.firstInMatchingEdge (experiment.priority ω) v ∧
          available.availableEdges (experiment.priority ω) v = S)
  let hBdec : ∀ v S, DecidablePred (B v S) :=
    fun v S => Classical.decPred (B v S)
  have first_event : ∀ v : V,
      experiment.eventFiniteComparison
        (fun ω => available.firstInMatchingEdge (experiment.priority ω) v) := by
    intro v
    have h := experiment.event_edgeAvailability v (available.matchingEdge v)
    convert h using 1
    funext ω
    apply propext
    constructor
    · intro hfirst
      exact available.matchingEdge_available_of_first (experiment.priority ω) v hfirst
    · intro hmem
      exact ((available.availableEdges_spec (experiment.priority ω) v
        (available.matchingEdge v)).mp hmem).2.2.1
  have event_true : ∀ v : V,
      experiment.eventFiniteComparison (fun _ : experiment.PrioritySample => True) := by
    intro v
    have hNotFirst := experiment.event_compl
      (fun ω => available.firstInMatchingEdge (experiment.priority ω) v)
      (first_event v)
    have hU := experiment.event_union
      (fun ω => available.firstInMatchingEdge (experiment.priority ω) v)
      (fun ω => ¬ available.firstInMatchingEdge (experiment.priority ω) v)
      (first_event v) hNotFirst
    convert hU using 1
    funext ω
    apply propext
    constructor
    · intro _h
      by_cases hfirst : available.firstInMatchingEdge (experiment.priority ω) v
      · exact Or.inl hfirst
      · exact Or.inr hfirst
    · intro _h
      trivial
  have event_false : ∀ v : V,
      experiment.eventFiniteComparison (fun _ : experiment.PrioritySample => False) := by
    intro v
    have h := experiment.event_compl (fun _ : experiment.PrioritySample => True)
      (event_true v)
    convert h using 1
    funext ω
    simp
  have available_eq_event : ∀ (v : V) (S : Finset (Finset V)),
      experiment.eventFiniteComparison
        (fun ω => available.availableEdges (experiment.priority ω) v = S) := by
    intro v S
    have mem_iff_event : ∀ f : Finset V,
        experiment.eventFiniteComparison
          (fun ω => (f ∈ available.availableEdges (experiment.priority ω) v ↔ f ∈ S)) := by
      intro f
      by_cases hfS : f ∈ S
      · have h := experiment.event_edgeAvailability v f
        convert h using 1
        funext ω
        apply propext
        simp [hfS]
      · have h := experiment.event_compl
          (fun ω => f ∈ available.availableEdges (experiment.priority ω) v)
          (experiment.event_edgeAvailability v f)
        convert h using 1
        funext ω
        apply propext
        simp [hfS]
    have all_mem_event : ∀ T : Finset (Finset V),
        experiment.eventFiniteComparison
          (fun ω => ∀ f ∈ T,
            (f ∈ available.availableEdges (experiment.priority ω) v ↔ f ∈ S)) := by
      intro T
      refine Finset.induction_on T ?base ?step
      · let C : experiment.PrioritySample → Prop := fun _ => True
        have hC : experiment.eventFiniteComparison C := by
          simpa [C] using event_true v
        convert hC using 1
        funext ω
        simp [C]
      · intro a T ha ih
        have hI := experiment.event_inter
          (fun ω => (a ∈ available.availableEdges (experiment.priority ω) v ↔ a ∈ S))
          (fun ω => ∀ f ∈ T,
            (f ∈ available.availableEdges (experiment.priority ω) v ↔ f ∈ S))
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
        · rintro ⟨haIff, hT⟩ f hf
          rcases (by simpa [Finset.mem_insert] using hf : f = a ∨ f ∈ T) with rfl | hfT
          · exact haIff
          · exact hT f hfT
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
  have hBfinite : ∀ v S, experiment.eventFiniteComparison (B v S) := by
    intro v S
    have hNotFirst := experiment.event_compl
      (fun ω => available.firstInMatchingEdge (experiment.priority ω) v)
      (first_event v)
    have hFirstAndSet := experiment.event_inter
      (fun ω => available.firstInMatchingEdge (experiment.priority ω) v)
      (fun ω => available.availableEdges (experiment.priority ω) v = S)
      (first_event v) (available_eq_event v S)
    by_cases hS : S = ∅
    · have hLeft : experiment.eventFiniteComparison
          (fun ω => ¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅) := by
        convert hNotFirst using 1
        funext ω
        simp [hS]
      exact experiment.event_union
        (fun ω => ¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅)
        (fun ω => available.firstInMatchingEdge (experiment.priority ω) v ∧
          available.availableEdges (experiment.priority ω) v = S)
        hLeft hFirstAndSet
    · have hLeft : experiment.eventFiniteComparison
          (fun ω => ¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅) := by
        convert event_false v using 1
        funext ω
        simp [hS]
      exact experiment.event_union
        (fun ω => ¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅)
        (fun ω => available.firstInMatchingEdge (experiment.priority ω) v ∧
          available.availableEdges (experiment.priority ω) v = S)
        hLeft hFirstAndSet
  have hBiff : ∀ v S ω,
      B v S ω ↔
        (¬ available.firstInMatchingEdge (experiment.priority ω) v ∧ S = ∅) ∨
          (available.firstInMatchingEdge (experiment.priority ω) v ∧
            available.availableEdges (experiment.priority ω) v = S) := by
    intro v S ω
    rfl
  have partition_sum_eq :
      ∀ (v : V) (ω : experiment.PrioritySample),
        (Finset.univ : Finset (Finset (Finset V))).sum
            (fun S =>
              (if S = ∅ then 0 else Real.log (S.card : ℝ)) *
                if B v S ω then (1 : ℝ) else 0) =
          Real.log (available.availableCount (experiment.priority ω) v : ℝ) := by
    intro v ω
    by_cases hfirst : available.firstInMatchingEdge (experiment.priority ω) v
    · have hsingle := Finset.sum_eq_single
        (available.availableEdges (experiment.priority ω) v)
        (fun S _ hS => by
          have hnot : ¬ B v S ω := by
            intro hcell
            rcases (hBiff v S ω).mp hcell with ⟨hnfirst, _⟩ | ⟨_, hEq⟩
            · exact hnfirst hfirst
            · exact hS hEq.symm
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Finset (Finset V))))
        (f := fun S =>
          (if S = ∅ then 0 else Real.log (S.card : ℝ)) *
            if B v S ω then (1 : ℝ) else 0)
      have hcell : B v (available.availableEdges (experiment.priority ω) v) ω := by
        exact (hBiff v (available.availableEdges (experiment.priority ω) v) ω).mpr
          (Or.inr ⟨hfirst, rfl⟩)
      have hAne : available.availableEdges (experiment.priority ω) v ≠ ∅ := by
        intro hEmpty
        have hmem := available.matchingEdge_available_of_first
          (experiment.priority ω) v hfirst
        simpa [hEmpty] using hmem
      have hcount := available.availableCount_eq_card_of_first
        (experiment.priority ω) v hfirst
      rw [hsingle, hcount]
      simp [hcell, hAne]
    · have hsingle := Finset.sum_eq_single (∅ : Finset (Finset V))
        (fun S _ hS => by
          have hnot : ¬ B v S ω := by
            intro hcell
            rcases (hBiff v S ω).mp hcell with ⟨_, hEq⟩ | ⟨hfirst', _⟩
            · exact hS hEq
            · exact hfirst hfirst'
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Finset (Finset V))))
        (f := fun S =>
          (if S = ∅ then 0 else Real.log (S.card : ℝ)) *
            if B v S ω then (1 : ℝ) else 0)
      have hcell : B v (∅ : Finset (Finset V)) ω := by
        exact (hBiff v ∅ ω).mpr (Or.inl ⟨hfirst, rfl⟩)
      have hcount := available.availableCount_eq_one_of_not_first
        (experiment.priority ω) v hfirst
      rw [hsingle, hcount]
      simp [hcell]
  refine ⟨B, hBdec, hBfinite, hBiff, ?_⟩
  intro ω
  refine Finset.sum_congr rfl ?_
  intro v hv
  simpa [mul_ite] using (partition_sum_eq v ω).symm

end EntropyMethodsFormalization
