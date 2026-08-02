import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaPriorityExperimentFiniteTieUnionNull]
theorem LuriaPriorityExperimentFiniteTieUnionNull
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    {k d : ℕ} {huniform : HypergraphKUniform H k}
    {hregular : HypergraphDRegular H d}
    {available : LuriaAvailableEdges H X}
    (experiment :
      LuriaPriorityExperiment H X k d huniform hregular available)
    {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (u v : ι → V) (anchor : V)
    (hneq : ∀ i ∈ s, u i ≠ v i) :
    experiment.eventFiniteComparison
        (fun ω => ∃ i ∈ s,
          experiment.priority ω (u i) = experiment.priority ω (v i)) ∧
      experiment.unconditionalExpectation
        (fun ω =>
          if ∃ i ∈ s,
              experiment.priority ω (u i) = experiment.priority ω (v i)
          then (1 : ℝ) else 0) = 0 := by
-- BODY
  classical
  refine Finset.induction_on s ?base ?step hneq
  · intro hneq_empty
    have htrue :
        experiment.eventFiniteComparison
          (fun ω => experiment.priority ω anchor = experiment.priority ω anchor) :=
      experiment.event_priority_eq_priority anchor anchor
    have hfalse :
        experiment.eventFiniteComparison (fun _ : experiment.PrioritySample => False) := by
      simpa using
        experiment.event_compl
          (fun ω => experiment.priority ω anchor = experiment.priority ω anchor) htrue
    have hzero_const :
        experiment.unconditionalExpectation
          (fun _ : experiment.PrioritySample => (0 : ℝ)) = 0 := by
      simpa using
        (experiment.unconditionalExpectation_finite_linear_combination
          Empty (fun e : Empty => (0 : ℝ))
          (fun e (_ω : experiment.PrioritySample) => False)
          (by intro e; cases e))
    refine ⟨?_, ?_⟩
    · simpa using hfalse
    · simpa using hzero_const
  · intro a s has ih hneq_insert
    have hneq_s : ∀ i ∈ s, u i ≠ v i := by
      intro i hi
      exact hneq_insert i (by simp [hi])
    rcases ih hneq_s with ⟨hfinite_s, hnull_s⟩
    have htie_finite :
        experiment.eventFiniteComparison
          (fun ω => experiment.priority ω (u a) = experiment.priority ω (v a)) :=
      experiment.event_priority_eq_priority (u a) (v a)
    have hfinite_insert :
        experiment.eventFiniteComparison
          (fun ω => ∃ i ∈ insert a s,
            experiment.priority ω (u i) = experiment.priority ω (v i)) := by
      convert
        experiment.event_union
          (fun ω => experiment.priority ω (u a) = experiment.priority ω (v a))
          (fun ω => ∃ i ∈ s,
            experiment.priority ω (u i) = experiment.priority ω (v i))
          htie_finite hfinite_s using 1
      ext ω
      constructor
      · intro h
        rcases h with ⟨i, hi, htie⟩
        rcases Finset.mem_insert.mp hi with rfl | hi_s
        · exact Or.inl htie
        · exact Or.inr ⟨i, hi_s, htie⟩
      · intro h
        rcases h with htie | ⟨i, hi_s, htie⟩
        · exact ⟨a, Finset.mem_insert_self a s, htie⟩
        · exact ⟨i, Finset.mem_insert_of_mem hi_s, htie⟩
    have htie_null :
        experiment.unconditionalExpectation
          (fun ω =>
            if experiment.priority ω (u a) = experiment.priority ω (v a)
            then (1 : ℝ) else 0) = 0 :=
      experiment.priority_tie_unconditionalExpectation_eq_zero
        (hneq_insert a (Finset.mem_insert_self a s))
    have hcongr :
        experiment.unconditionalExpectation
            (fun ω =>
              if ∃ i ∈ insert a s,
                  experiment.priority ω (u i) = experiment.priority ω (v i)
              then (1 : ℝ) else 0) =
          experiment.unconditionalExpectation
            (fun ω =>
              if experiment.priority ω (u a) = experiment.priority ω (v a)
              then (1 : ℝ) else 0) := by
      refine
        experiment.unconditionalExpectation_congr_of_event_null
          (fun ω => ∃ i ∈ s,
            experiment.priority ω (u i) = experiment.priority ω (v i))
          hfinite_s hnull_s _ _ ?_
      intro ω hnot_s
      by_cases htie : experiment.priority ω (u a) = experiment.priority ω (v a)
      · simp [htie]
      · have hnot_insert :
            ¬ ∃ i ∈ insert a s,
              experiment.priority ω (u i) = experiment.priority ω (v i) := by
          intro h
          rcases h with ⟨i, hi, hi_tie⟩
          rcases Finset.mem_insert.mp hi with rfl | hi_s
          · exact htie hi_tie
          · exact hnot_s ⟨i, hi_s, hi_tie⟩
        rw [if_neg hnot_insert, if_neg htie]
    refine ⟨hfinite_insert, ?_⟩
    exact hcongr.trans htie_null

end EntropyMethodsFormalization
