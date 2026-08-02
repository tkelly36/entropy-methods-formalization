import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaCoordinateSupportTieFreeAvailableComparison]
theorem LuriaCoordinateSupportTieFreeAvailableComparison {V : Type*}
    [Fintype V] [DecidableEq V] {H : FiniteHypergraph V}
    {X : {X : Finset (Finset V) // HypergraphPerfectMatching H X}}
    {k d : ℕ} {huniform : HypergraphKUniform H k}
    {hregular : HypergraphDRegular H d}
    [DecidablePred (fun Y : Finset (Finset V) => HypergraphPerfectMatching H Y)]
    (available :
      ∀ Y : {Y : Finset (Finset V) // HypergraphPerfectMatching H Y},
        LuriaAvailableEdges H Y)
    (experiment :
      LuriaPriorityExperiment H X k d huniform hregular (available X))
    (ρ : V ≃ Fin (Fintype.card V)) (ω : experiment.PrioritySample)
    (v : V)
    (hρ : experiment.priorityOrdering ω = ρ)
    (hnotie : ∀ u w : V, u ≠ w →
      experiment.priority ω u ≠ experiment.priority ω w) :
    let coordinateSupport : Finset (Finset V) :=
      ((Finset.univ :
          Finset {Y : Finset (Finset V) // HypergraphPerfectMatching H Y}).filter
        (fun Y =>
          ∀ u : V, (ρ u).val < (ρ v).val →
            (available Y).matchingEdge u = (available X).matchingEdge u)).image
        (fun Y => (available Y).matchingEdge v)
    ((available X).firstInMatchingEdge (experiment.priority ω) v →
        coordinateSupport ⊆ (available X).availableEdges (experiment.priority ω) v ∧
          coordinateSupport.card ≤
            (available X).availableCount (experiment.priority ω) v) ∧
      (¬ (available X).firstInMatchingEdge (experiment.priority ω) v →
        coordinateSupport.card ≤ 1 ∧
          (available X).availableCount (experiment.priority ω) v = 1) := by
-- BODY
  classical
  intro coordinateSupport
  constructor
  · intro hfirst
    have hsupport_subset :
        coordinateSupport ⊆ (available X).availableEdges (experiment.priority ω) v := by
      intro f hf
      simp only [coordinateSupport, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hf
      rcases hf with ⟨Y, hprefix, rfl⟩
      have hf_edges : (available Y).matchingEdge v ∈ H.edges :=
        Y.2.1 ((available Y).matchingEdge_mem v)
      have hvf : v ∈ (available Y).matchingEdge v :=
        (available Y).vertex_mem_matchingEdge v
      refine ((available X).availableEdges_spec (experiment.priority ω) v
        ((available Y).matchingEdge v)).mpr ?_
      refine ⟨hf_edges, hvf, hfirst, ?_⟩
      by_cases hsame :
          (available Y).matchingEdge v = (available X).matchingEdge v
      · exact Or.inl hsame
      · refine Or.inr ?_
        by_cases hbad :
            (available Y).matchingEdge v ∈ LuriaBadEdgesThrough H X v
        · exact Or.inl hbad
        · refine Or.inr ?_
          intro w hwf hwv u hu
          by_contra hnot_lt
          have huv : u ≠ v := by
            intro huv_eq
            subst u
            have hxw_eq_xv :
                (available X).matchingEdge w = (available X).matchingEdge v := by
              exact ((available X).matchingEdge_eq_of_mem v
                ((available X).matchingEdge w)
                ((available X).matchingEdge_mem w) hu).symm
            have hw_in_xv : w ∈ (available X).matchingEdge v := by
              simpa [hxw_eq_xv] using (available X).vertex_mem_matchingEdge w
            have hbad' :
                (available Y).matchingEdge v ∈ LuriaBadEdgesThrough H X v := by
              simp only [LuriaBadEdgesThrough, LuriaBadEdges, Finset.mem_filter]
              refine ⟨⟨hf_edges, ?_⟩, hvf⟩
              refine ⟨(available X).matchingEdge v, (available X).matchingEdge_mem v, ?_⟩
              have hv_inter :
                  v ∈ (available Y).matchingEdge v ∩ (available X).matchingEdge v := by
                simp [hvf, (available X).vertex_mem_matchingEdge v]
              have hw_inter :
                  w ∈ (available Y).matchingEdge v ∩ (available X).matchingEdge v := by
                simp [hwf, hw_in_xv]
              have htwo :
                  ({v, w} : Finset V) ⊆
                    (available Y).matchingEdge v ∩ (available X).matchingEdge v := by
                intro a ha
                simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                rcases ha with rfl | rfl
                · exact hv_inter
                · exact hw_inter
              have hcard_pair : ({v, w} : Finset V).card = 2 := by
                have hvw : v ≠ w := Ne.symm hwv
                simp [hvw]
              have hle := Finset.card_le_card htwo
              omega
            exact hbad hbad'
          have hle_vu : experiment.priority ω v ≤ experiment.priority ω u :=
            le_of_not_gt hnot_lt
          have hlt_vu : experiment.priority ω v < experiment.priority ω u := by
            exact lt_of_le_of_ne hle_vu (hnotie v u (Ne.symm huv))
          have horder_uv :
              ((experiment.priorityOrdering ω) u).val <
                ((experiment.priorityOrdering ω) v).val :=
            experiment.priorityOrdering_respects_strict_priority ω hlt_vu
          have hprefix_u :
              (available Y).matchingEdge u = (available X).matchingEdge u := by
            exact hprefix u (by simpa [hρ] using horder_uv)
          have hxuw :
              (available X).matchingEdge u = (available X).matchingEdge w := by
            exact (available X).matchingEdge_eq_of_mem u
              ((available X).matchingEdge w) ((available X).matchingEdge_mem w) hu
          have hyu_mem : (available Y).matchingEdge u ∈ Y.1 :=
            (available Y).matchingEdge_mem u
          have hyv_mem : (available Y).matchingEdge v ∈ Y.1 :=
            (available Y).matchingEdge_mem v
          have hw_yu : w ∈ (available Y).matchingEdge u := by
            simpa [hprefix_u, hxuw] using
              (available X).vertex_mem_matchingEdge w
          have hy_eq :
              (available Y).matchingEdge u = (available Y).matchingEdge v := by
            by_contra hne
            have hdisj := Y.2.2.1 ((available Y).matchingEdge u) hyu_mem
              ((available Y).matchingEdge v) hyv_mem hne
            exact (Finset.disjoint_left.mp hdisj) hw_yu hwf
          have hf_eq_xw :
              (available Y).matchingEdge v = (available X).matchingEdge w := by
            calc
              (available Y).matchingEdge v = (available Y).matchingEdge u := hy_eq.symm
              _ = (available X).matchingEdge u := hprefix_u
              _ = (available X).matchingEdge w := hxuw
          have hf_eq_xv :
              (available Y).matchingEdge v = (available X).matchingEdge v := by
            calc
              (available Y).matchingEdge v = (available X).matchingEdge w := hf_eq_xw
              _ = (available X).matchingEdge v := ((available X).matchingEdge_eq_of_mem v
              ((available X).matchingEdge w)
              ((available X).matchingEdge_mem w) (by simpa [← hf_eq_xw] using hvf)).symm
          exact hsame hf_eq_xv
    constructor
    · exact hsupport_subset
    · have hcount :
          (available X).availableCount (experiment.priority ω) v =
            ((available X).availableEdges (experiment.priority ω) v).card :=
        (available X).availableCount_eq_card_of_first (experiment.priority ω) v hfirst
      rw [hcount]
      exact Finset.card_le_card hsupport_subset
  · intro hnotfirst
    have hnotforall :
        ¬ (∀ u ∈ (available X).matchingEdge v, u ≠ v →
          experiment.priority ω u < experiment.priority ω v) := by
      intro hforall
      exact hnotfirst
        (((available X).firstInMatchingEdge_iff (experiment.priority ω) v).mpr
          hforall)
    push Not at hnotforall
    rcases hnotforall with ⟨u, huXv, huv, hnotlt_uv⟩
    have hle_vu : experiment.priority ω v ≤ experiment.priority ω u := hnotlt_uv
    have hlt_vu : experiment.priority ω v < experiment.priority ω u := by
      exact lt_of_le_of_ne hle_vu (hnotie v u (Ne.symm huv))
    have horder_uv :
        ((experiment.priorityOrdering ω) u).val <
          ((experiment.priorityOrdering ω) v).val :=
      experiment.priorityOrdering_respects_strict_priority ω hlt_vu
    have hsupport_singleton :
        coordinateSupport ⊆ ({(available X).matchingEdge v} : Finset (Finset V)) := by
      intro f hf
      simp only [coordinateSupport, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and] at hf
      rcases hf with ⟨Y, hprefix, rfl⟩
      have hprefix_u :
          (available Y).matchingEdge u = (available X).matchingEdge u := by
        exact hprefix u (by simpa [hρ] using horder_uv)
      have hxu_eq_xv :
          (available X).matchingEdge u = (available X).matchingEdge v := by
        exact (available X).matchingEdge_eq_of_mem u
          ((available X).matchingEdge v) ((available X).matchingEdge_mem v) huXv
      have hyu_mem : (available Y).matchingEdge u ∈ Y.1 :=
        (available Y).matchingEdge_mem u
      have hyv_mem : (available Y).matchingEdge v ∈ Y.1 :=
        (available Y).matchingEdge_mem v
      have hv_yu : v ∈ (available Y).matchingEdge u := by
        simpa [hprefix_u, hxu_eq_xv] using
          (available X).vertex_mem_matchingEdge v
      have hv_yv : v ∈ (available Y).matchingEdge v :=
        (available Y).vertex_mem_matchingEdge v
      have hy_eq :
          (available Y).matchingEdge u = (available Y).matchingEdge v := by
        by_contra hne
        have hdisj := Y.2.2.1 ((available Y).matchingEdge u) hyu_mem
          ((available Y).matchingEdge v) hyv_mem hne
        exact (Finset.disjoint_left.mp hdisj) hv_yu hv_yv
      have hyv_eq_xv :
          (available Y).matchingEdge v = (available X).matchingEdge v := by
        calc
          (available Y).matchingEdge v = (available Y).matchingEdge u := hy_eq.symm
          _ = (available X).matchingEdge u := hprefix_u
          _ = (available X).matchingEdge v := hxu_eq_xv
      simp [hyv_eq_xv]
    constructor
    · have hle := Finset.card_le_card hsupport_singleton
      simpa using hle
    · exact (available X).availableCount_eq_one_of_not_first
        (experiment.priority ω) v hnotfirst

end EntropyMethodsFormalization
