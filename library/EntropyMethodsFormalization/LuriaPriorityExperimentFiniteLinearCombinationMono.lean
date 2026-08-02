import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaPriorityExperimentFiniteLinearCombinationMono]
theorem LuriaPriorityExperimentFiniteLinearCombinationMono
    {V : Type*} [Fintype V] [DecidableEq V]
    {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    {k d : ℕ} {huniform : HypergraphKUniform H k}
    {hregular : HypergraphDRegular H d}
    {available : LuriaAvailableEdges H X}
    (experiment :
      LuriaPriorityExperiment H X k d huniform hregular available)
    (ι : Type) [Fintype ι] (c e : ι → ℝ)
    (B : ι → experiment.PrioritySample → Prop)
    [∀ i, DecidablePred (B i)]
    (hB : ∀ i, experiment.eventFiniteComparison (B i))
    (hce : ∀ i, c i ≤ e i) :
    experiment.unconditionalExpectation
        (fun ω =>
          (Finset.univ : Finset ι).sum
            (fun i => c i * if B i ω then (1 : ℝ) else 0)) ≤
      experiment.unconditionalExpectation
        (fun ω =>
          (Finset.univ : Finset ι).sum
            (fun i => e i * if B i ω then (1 : ℝ) else 0)) := by
-- BODY
  classical
  rw [experiment.unconditionalExpectation_finite_linear_combination ι c B hB]
  rw [experiment.unconditionalExpectation_finite_linear_combination ι e B hB]
  refine Finset.sum_le_sum ?_
  intro i _hi
  have hnonneg :
      0 ≤ experiment.unconditionalExpectation
        (fun ω => if B i ω then (1 : ℝ) else 0) :=
    experiment.unconditionalExpectation_indicator_nonnegative (B i) (hB i)
  exact mul_le_mul_of_nonneg_right (hce i) hnonneg

end EntropyMethodsFormalization
