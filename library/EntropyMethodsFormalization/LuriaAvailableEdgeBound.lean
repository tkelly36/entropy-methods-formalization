import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableCountExpectationSum
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaBadEdgesThrough
import EntropyMethodsFormalization.LuriaIndependentUniformPriorities
import EntropyMethodsFormalization.LuriaNonbadEdgeAvailabilityLowerTail
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaAvailableEdgeBound]
theorem LuriaAvailableEdgeBound {V : Type*} [Fintype V] [DecidableEq V]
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
    (∀ v : V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        experiment.firstEventProbability v t = t ^ (k - 1)) ∧
      (∀ v : V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        0 < experiment.firstEventProbability v t →
        experiment.conditionalExpectedAvailableCount v t ≤
          1 + ((LuriaBadEdgesThrough H
            (⟨X, hmatching⟩ :
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}) v).card : ℝ) +
            (d : ℝ) * t ^ (k * (k - 1))) := by
-- BODY
  classical
  constructor
  · intro v t ht0 ht1
    let A : Finset V := (available.matchingEdge v).erase v
    have hvA : v ∉ A := by
      simp [A]
    have hcard_edge : (available.matchingEdge v).card = k := by
      have hX : available.matchingEdge v ∈ X :=
        available.matchingEdge_mem v
      have hH : available.matchingEdge v ∈ H.edges :=
        hmatching.1 hX
      exact huniform (available.matchingEdge v) hH
    have hcardA : A.card = k - 1 := by
      simp [A, Finset.card_erase_of_mem (available.vertex_mem_matchingEdge v),
        hcard_edge]
    have hcongr :
        experiment.conditionalProbabilityGivenAlpha v t
            (fun ω =>
              available.firstInMatchingEdge (experiment.priority ω) v) =
          experiment.conditionalProbabilityGivenAlpha v t
            (fun ω => ∀ u ∈ A, experiment.priority ω u < t) := by
      apply experiment.conditionalProbabilityGivenAlpha_fiber_congr
      intro ω hω
      constructor
      · intro hfirst u hu
        have hu' :
            u ∈ available.matchingEdge v ∧ u ≠ v :=
          ⟨(Finset.mem_erase.mp hu).2, (Finset.mem_erase.mp hu).1⟩
        have hlt :=
          (available.firstInMatchingEdge_iff
            (experiment.priority ω) v).mp hfirst u hu'.1 hu'.2
        simpa [hω] using hlt
      · intro htail
        exact
          (available.firstInMatchingEdge_iff
            (experiment.priority ω) v).mpr
            (by
              intro u hu huv
              have huA : u ∈ A := by
                simp [A, hu, huv]
              simpa [hω] using htail u huA)
    calc
      experiment.firstEventProbability v t =
          experiment.conditionalProbabilityGivenAlpha v t
            (fun ω =>
              available.firstInMatchingEdge (experiment.priority ω) v) := by
            exact experiment.firstEventProbability_eq v t
      _ =
          experiment.conditionalProbabilityGivenAlpha v t
            (fun ω => ∀ u ∈ A, experiment.priority ω u < t) := hcongr
      _ = t ^ A.card := by
            exact
              experiment.priorities_independent_uniform.lowerTailProbabilityGivenAlpha
                v t A hvA ht0 ht1
      _ = t ^ (k - 1) := by
            rw [hcardA]
  · intro v t ht0 ht1 hfirstPos
    have hsum :=
      LuriaAvailableCountExpectationSum H X k d huniform hregular hmatching
        available experiment v t hfirstPos
    let S : Finset (Finset V) := H.edges.filter fun f => v ∈ f
    let bad : Finset (Finset V) :=
      LuriaBadEdgesThrough H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X}) v
    let m : Finset V := available.matchingEdge v
    let tail : ℝ := t ^ (k * (k - 1))
    have htail_nonneg : 0 ≤ tail := by
      exact pow_nonneg ht0 _
    have hterm :
        ∀ f ∈ S,
          experiment.edgeAvailabilityProbability v t f ≤
            (if f = m then (1 : ℝ) else 0) +
              (if f ∈ bad then (1 : ℝ) else 0) + tail := by
      intro f hf
      have hfH : f ∈ H.edges := (Finset.mem_filter.mp hf).1
      have hvf : v ∈ f := (Finset.mem_filter.mp hf).2
      by_cases hfm : f = m
      · have hle_one :
            experiment.edgeAvailabilityProbability v t f ≤ 1 := by
          rw [experiment.edgeAvailabilityProbability_eq v t f]
          exact
            experiment.conditionalProbabilityGivenAlphaAndFirst_le_one
              v t (fun ω => f ∈ available.availableEdges (experiment.priority ω) v)
              (experiment.event_edgeAvailability v f)
        split_ifs with hbad
        · linarith
        · linarith
      · by_cases hbad : f ∈ bad
        · have hle_one :
              experiment.edgeAvailabilityProbability v t f ≤ 1 := by
            rw [experiment.edgeAvailabilityProbability_eq v t f]
            exact
              experiment.conditionalProbabilityGivenAlphaAndFirst_le_one
                v t (fun ω => f ∈ available.availableEdges (experiment.priority ω) v)
                (experiment.event_edgeAvailability v f)
          simp [hfm, hbad]
          linarith
        · have htail :
              experiment.edgeAvailabilityProbability v t f ≤ tail := by
            dsimp [tail]
            exact
              LuriaNonbadEdgeAvailabilityLowerTail H X k d huniform hregular
                hmatching available experiment v t f ht0 ht1 hfirstPos
                hfH hvf hfm hbad
          simp [hfm, hbad]
          exact htail
    have hmatch_sum_le :
        S.sum (fun f => if f = m then (1 : ℝ) else 0) ≤ 1 := by
      have hcard_le : (S.filter fun f => f = m).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        have ham : a = m := (Finset.mem_filter.mp ha).2
        have hbm : b = m := (Finset.mem_filter.mp hb).2
        exact ham.trans hbm.symm
      have hsum_eq :
          S.sum (fun f => if f = m then (1 : ℝ) else 0) =
            ((S.filter fun f => f = m).card : ℝ) := by
        rw [← Finset.sum_filter]
        simp
      rw [hsum_eq]
      exact_mod_cast hcard_le
    have hbad_filter : S.filter (fun f => f ∈ bad) = bad := by
      ext f
      constructor
      · intro hf
        exact (Finset.mem_filter.mp hf).2
      · intro hf
        have hfbad : f ∈ LuriaBadEdges H
            (⟨X, hmatching⟩ :
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}) :=
          (Finset.mem_filter.mp hf).1
        have hvf : v ∈ f := (Finset.mem_filter.mp hf).2
        have hfH : f ∈ H.edges := (Finset.mem_filter.mp hfbad).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨hfH, hvf⟩, hf⟩
    have hbad_sum_eq :
        S.sum (fun f => if f ∈ bad then (1 : ℝ) else 0) =
          (bad.card : ℝ) := by
      rw [← Finset.sum_filter, hbad_filter]
      simp
    have hS_card : S.card = d := by
      exact hregular v
    calc
      experiment.conditionalExpectedAvailableCount v t =
          S.sum (fun f => experiment.edgeAvailabilityProbability v t f) := by
            simpa [S] using hsum
      _ ≤
          S.sum
            (fun f =>
              (if f = m then (1 : ℝ) else 0) +
                (if f ∈ bad then (1 : ℝ) else 0) + tail) := by
            exact Finset.sum_le_sum hterm
      _ =
          S.sum (fun f => if f = m then (1 : ℝ) else 0) +
            S.sum (fun f => if f ∈ bad then (1 : ℝ) else 0) +
              (S.card : ℝ) * tail := by
            simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
              mul_comm]
      _ ≤
          1 + (bad.card : ℝ) + (d : ℝ) * tail := by
            rw [hbad_sum_eq, hS_card]
            linarith
      _ =
          1 + ((LuriaBadEdgesThrough H
            (⟨X, hmatching⟩ :
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}) v).card : ℝ) +
            (d : ℝ) * t ^ (k * (k - 1)) := by
            rfl

end EntropyMethodsFormalization
