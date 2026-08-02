import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaOrderingSupportFinitePartition]
theorem LuriaOrderingSupportFinitePartition {V : Type*} [Fintype V]
    [DecidableEq V] {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    {k d : ℕ} {huniform : HypergraphKUniform H k}
    {hregular : HypergraphDRegular H d}
    [DecidablePred (fun Y : Finset (Finset V) => HypergraphPerfectMatching H Y)]
    (available :
      ∀ Y : {Y : Finset (Finset V) // HypergraphPerfectMatching H Y},
        LuriaAvailableEdges H Y)
    (experiment :
      LuriaPriorityExperiment H X k d huniform hregular (available X)) :
    let coordinateSupport :
        (V ≃ Fin (Fintype.card V)) → V → Finset (Finset V) :=
      fun ρ v =>
        ((Finset.univ :
            Finset {Y : Finset (Finset V) // HypergraphPerfectMatching H Y}).filter
          (fun Y =>
            ∀ u : V, (ρ u).val < (ρ v).val →
              (available Y).matchingEdge u = (available X).matchingEdge u)).image
          (fun Y => (available Y).matchingEdge v)
    ∃ B : (V ≃ Fin (Fintype.card V)) → experiment.PrioritySample → Prop,
      ∃ hBdec : ∀ ρ, DecidablePred (B ρ),
      (∀ ρ, experiment.eventFiniteComparison (B ρ)) ∧
        (∀ ρ ω, B ρ ω ↔ experiment.priorityOrdering ω = ρ) ∧
        ∀ ω : experiment.PrioritySample,
          (Finset.univ : Finset V).sum
              (fun v =>
                Real.log
                  ((coordinateSupport (experiment.priorityOrdering ω) v).card : ℝ)) =
            letI : ∀ ρ, DecidablePred (B ρ) := hBdec
            (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
              (fun ρ =>
                ((Finset.univ : Finset V).sum
                    (fun v =>
                      Real.log ((coordinateSupport ρ v).card : ℝ))) *
                  if B ρ ω then (1 : ℝ) else 0) := by
-- BODY
  classical
  intro coordinateSupport
  choose B hBfinite hBiff using experiment.event_priorityOrdering_eq
  let hBdec : ∀ ρ, DecidablePred (B ρ) := fun ρ => Classical.decPred (B ρ)
  refine ⟨B, hBdec, hBfinite, ?_, ?_⟩
  · intro ρ ω
    exact hBiff ρ ω
  · intro ω
    letI : ∀ ρ, DecidablePred (B ρ) := hBdec
    let c : (V ≃ Fin (Fintype.card V)) → ℝ := fun ρ =>
      (Finset.univ : Finset V).sum
        (fun v => Real.log ((coordinateSupport ρ v).card : ℝ))
    have hsingle' :
        (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
            (fun ρ => c ρ * if B ρ ω then (1 : ℝ) else 0) =
          c (experiment.priorityOrdering ω) *
            if B (experiment.priorityOrdering ω) ω then (1 : ℝ) else 0 := by
      refine Finset.sum_eq_single
        (s := (Finset.univ : Finset (V ≃ Fin (Fintype.card V))))
        (a := experiment.priorityOrdering ω)
        (f := fun ρ => c ρ * if B ρ ω then (1 : ℝ) else 0) ?_ ?_
      · intro ρ _hρ hne
        have hnot : ¬ B ρ ω := by
          intro hcell
          exact hne ((hBiff ρ ω).mp hcell).symm
        simp [hnot]
      · intro hnotmem
        simp at hnotmem
    have hcell :
        B (experiment.priorityOrdering ω) ω := by
      exact (hBiff (experiment.priorityOrdering ω) ω).mpr rfl
    have hsingle :
        (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
            (fun ρ => c ρ * if B ρ ω then (1 : ℝ) else 0) =
          c (experiment.priorityOrdering ω) := by
      simpa [hcell] using hsingle'
    symm
    simpa [c] using hsingle

end EntropyMethodsFormalization
