import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaBadEdges
import EntropyMethodsFormalization.LuriaBadEdgesThrough
import EntropyMethodsFormalization.LuriaIndependentUniformPriorities
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaNonbadEdgeAvailabilityLowerTail]
theorem LuriaNonbadEdgeAvailabilityLowerTail {V : Type*} [Fintype V]
    [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k d : ℕ)
    (huniform : HypergraphKUniform H k)
    (hregular : HypergraphDRegular H d)
    (hmatching : HypergraphPerfectMatching H X)
    (available :
      LuriaAvailableEdges H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X}))
    (experiment :
      LuriaPriorityExperiment H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X})
        k d huniform hregular available) :
    ∀ (v : V) (t : ℝ) (f : Finset V), 0 ≤ t → t ≤ 1 →
      0 < experiment.firstEventProbability v t →
      f ∈ H.edges → v ∈ f → f ≠ available.matchingEdge v →
      f ∉ LuriaBadEdgesThrough H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X}) v →
        experiment.edgeAvailabilityProbability v t f ≤
          t ^ (k * (k - 1)) := by
-- BODY
  intro v t f ht0 ht1 hfirst_pos hfedge hvf hne hnotbadThrough
  let Xsub : {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
    ⟨X, hmatching⟩
  let S : Finset V := f.erase v
  let A : Finset V := S.biUnion available.matchingEdge
  have hnotbad : f ∉ LuriaBadEdges H Xsub := by
    intro hfbad
    exact hnotbadThrough (by
      exact Finset.mem_filter.mpr ⟨hfbad, hvf⟩)
  have hnoLarge :
      ∀ e ∈ X, ¬ 1 < (f ∩ e).card := by
    intro e he hlarge
    exact hnotbad
      (Finset.mem_filter.mpr ⟨hfedge, ⟨e, he, hlarge⟩⟩)
  have hmatchingEdge_ne_of_mem_erase :
      ∀ {w : V}, w ∈ S → available.matchingEdge w ≠ available.matchingEdge v := by
    intro w hw hEq
    have hwf : w ∈ f := by
      simpa [S] using (Finset.mem_erase.mp hw).2
    have hwne : w ≠ v := by
      exact (Finset.mem_erase.mp hw).1
    have hwm : w ∈ available.matchingEdge w :=
      available.vertex_mem_matchingEdge w
    have hvm_as_w : v ∈ available.matchingEdge w := by
      simpa [hEq] using available.vertex_mem_matchingEdge v
    have hlarge : 1 < (f ∩ available.matchingEdge w).card := by
      rw [Finset.one_lt_card]
      refine ⟨w, ?_, v, ?_, hwne⟩
      · exact Finset.mem_inter.mpr ⟨hwf, hwm⟩
      · exact Finset.mem_inter.mpr ⟨hvf, hvm_as_w⟩
    exact hnoLarge (available.matchingEdge w) (available.matchingEdge_mem w) hlarge
  have hmatchingEdge_inj_on_S :
      ∀ {w₁ : V}, w₁ ∈ S → ∀ {w₂ : V}, w₂ ∈ S →
        available.matchingEdge w₁ = available.matchingEdge w₂ → w₁ = w₂ := by
    intro w₁ hw₁ w₂ hw₂ hEq
    by_contra hne12
    have hw₁f : w₁ ∈ f := by
      simpa [S] using (Finset.mem_erase.mp hw₁).2
    have hw₂f : w₂ ∈ f := by
      simpa [S] using (Finset.mem_erase.mp hw₂).2
    have hlarge : 1 < (f ∩ available.matchingEdge w₁).card := by
      rw [Finset.one_lt_card]
      refine ⟨w₁, ?_, w₂, ?_, hne12⟩
      · exact Finset.mem_inter.mpr
          ⟨hw₁f, available.vertex_mem_matchingEdge w₁⟩
      · exact Finset.mem_inter.mpr
          ⟨hw₂f, by
            simpa [← hEq] using available.vertex_mem_matchingEdge w₂⟩
    exact hnoLarge (available.matchingEdge w₁)
      (available.matchingEdge_mem w₁) hlarge
  have hpairwise :
      (↑S : Set V).PairwiseDisjoint available.matchingEdge := by
    intro w₁ hw₁ w₂ hw₂ hne12
    have hedge_ne : available.matchingEdge w₁ ≠ available.matchingEdge w₂ := by
      intro hEq
      exact hne12 (hmatchingEdge_inj_on_S hw₁ hw₂ hEq)
    exact hmatching.2.1 (available.matchingEdge w₁)
      (available.matchingEdge_mem w₁) (available.matchingEdge w₂)
      (available.matchingEdge_mem w₂) hedge_ne
  have hA_card : A.card = k * (k - 1) := by
    calc
      A.card = ∑ w ∈ S, (available.matchingEdge w).card := by
        simpa [A] using Finset.card_biUnion hpairwise
      _ = ∑ _w ∈ S, k := by
        refine Finset.sum_congr rfl ?_
        intro w hw
        have hedge : available.matchingEdge w ∈ H.edges :=
          hmatching.1 (available.matchingEdge_mem w)
        exact huniform (available.matchingEdge w) hedge
      _ = S.card * k := by
        exact Finset.sum_const_nat (fun _ _ => rfl)
      _ = (k - 1) * k := by
        have hfcard : f.card = k := huniform f hfedge
        have hScard : S.card = k - 1 := by
          simpa [S, hfcard] using Finset.card_erase_of_mem hvf
        simp [hScard]
      _ = k * (k - 1) := Nat.mul_comm (k - 1) k
  have hA_disjoint_Xv : Disjoint A (available.matchingEdge v) := by
    dsimp [A]
    rw [Finset.disjoint_biUnion_left]
    intro w hw
    exact hmatching.2.1 (available.matchingEdge w)
      (available.matchingEdge_mem w) (available.matchingEdge v)
      (available.matchingEdge_mem v) (hmatchingEdge_ne_of_mem_erase hw)
  have hv_notin_A : v ∉ A := by
    intro hvA
    exact (Finset.disjoint_left.mp hA_disjoint_Xv) hvA
      (available.vertex_mem_matchingEdge v)
  let B : experiment.PrioritySample → Prop :=
    fun ω => f ∈ available.availableEdges (experiment.priority ω) v
  let D : experiment.PrioritySample → Prop :=
    fun ω => ∀ u ∈ A, experiment.priority ω u < t
  have hB_event : experiment.eventFiniteComparison B := by
    simpa [B] using experiment.event_edgeAvailability v f
  have hD_event : experiment.eventFiniteComparison D := by
    simpa [D] using experiment.event_lowerTail v t A
  have himp :
      ∀ ω : experiment.PrioritySample, experiment.priority ω v = t →
        available.firstInMatchingEdge (experiment.priority ω) v →
        B ω → D ω := by
    intro ω hαv _ hB u huA
    rcases (Finset.mem_biUnion.mp (by simpa [A] using huA)) with ⟨w, hwS, huw⟩
    have hspec := (available.availableEdges_spec (experiment.priority ω) v f).mp
      (by simpa [B] using hB)
    rcases hspec with ⟨_, _, _, hsame | hbad | htail⟩
    · exact False.elim (hne hsame)
    · exact False.elim (hnotbadThrough hbad)
    · have hwf : w ∈ f := by
        simpa [S] using (Finset.mem_erase.mp hwS).2
      have hwne : w ≠ v := (Finset.mem_erase.mp hwS).1
      simpa [hαv] using htail w hwf hwne u huw
  have hmono :
      experiment.conditionalProbabilityGivenAlphaAndFirst v t B ≤
        experiment.conditionalProbabilityGivenAlphaAndFirst v t D :=
    experiment.conditionalProbabilityGivenAlphaAndFirst_mono_of_imp
      v t B D hB_event hD_event hfirst_pos himp
  have htail_eval :
      experiment.conditionalProbabilityGivenAlphaAndFirst v t D =
        t ^ A.card := by
    simpa [D] using
      (experiment.priorities_independent_uniform).lowerTailProbabilityGivenAlphaAndFirst
        v t A hv_notin_A hA_disjoint_Xv ht0 ht1
  calc
    experiment.edgeAvailabilityProbability v t f
        = experiment.conditionalProbabilityGivenAlphaAndFirst v t B := by
          simpa [B] using experiment.edgeAvailabilityProbability_eq v t f
    _ ≤ experiment.conditionalProbabilityGivenAlphaAndFirst v t D := hmono
    _ = t ^ A.card := htail_eval
    _ = t ^ (k * (k - 1)) := by
      rw [hA_card]

end EntropyMethodsFormalization
