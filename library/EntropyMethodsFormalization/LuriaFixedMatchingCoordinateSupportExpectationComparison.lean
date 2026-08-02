import EntropyMethodsFormalization.LuriaAvailableLogFinitePartition
import EntropyMethodsFormalization.LuriaCoordinateSupportTieFreeAvailableComparison
import EntropyMethodsFormalization.LuriaOrderingSupportFinitePartition
import EntropyMethodsFormalization.LuriaPriorityExperimentFiniteLinearCombinationMono
import EntropyMethodsFormalization.LuriaPriorityExperimentFiniteTieUnionNull

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFixedMatchingCoordinateSupportExpectationComparison]
theorem LuriaFixedMatchingCoordinateSupportExpectationComparison {V : Type*}
    [Fintype V] [DecidableEq V] {H : FiniteHypergraph V}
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
    experiment.unconditionalExpectation
        (fun ω =>
          (Finset.univ : Finset V).sum
            (fun v =>
              Real.log
                ((coordinateSupport (experiment.priorityOrdering ω) v).card : ℝ))) ≤
      experiment.unconditionalExpectation
        (fun ω =>
          (Finset.univ : Finset V).sum
            (fun v =>
              Real.log
                ((available X).availableCount (experiment.priority ω) v : ℝ))) := by
-- BODY
  classical
  intro coordinateSupport
  by_cases hV : Nonempty V
  · let tieRaw : Finset {p : V × V // p.1 ≠ p.2} := Finset.univ
    let tieU : {p : V × V // p.1 ≠ p.2} → V := fun p => p.1.1
    let tieW : {p : V × V // p.1 ≠ p.2} → V := fun p => p.1.2
    obtain ⟨anchor⟩ := hV
    have htie :=
      LuriaPriorityExperimentFiniteTieUnionNull (V := V) (H := H) (X := X)
        (k := k) (d := d) (huniform := huniform) (hregular := hregular)
        (available := available X) experiment tieRaw tieU tieW anchor (by
          intro p hp
          exact p.2)
    let T : experiment.PrioritySample → Prop :=
      fun ω => ∃ p ∈ tieRaw, experiment.priority ω (tieU p) =
        experiment.priority ω (tieW p)
    have hTfinite : experiment.eventFiniteComparison T := by
      simpa [T] using htie.1
    have hTnull :
        experiment.unconditionalExpectation
          (fun ω => if T ω then (1 : ℝ) else 0) = 0 := by
      simpa [T] using htie.2
    rcases LuriaOrderingSupportFinitePartition (V := V) (H := H) (X := X)
        (k := k) (d := d) (huniform := huniform) (hregular := hregular)
        available experiment with
      ⟨O, hOdec, hOfinite, hOiff, hOsum⟩
    rcases LuriaAvailableLogFinitePartition (V := V) (H := H) (X := X)
        (k := k) (d := d) (huniform := huniform) (hregular := hregular)
        (available X) experiment with
      ⟨A, hAdec, hAfinite, hAiff, hAsum⟩
    let Raw := (V ≃ Fin (Fintype.card V)) × (V → Finset (Finset V))
    let Cell : Raw → experiment.PrioritySample → Prop :=
      fun r ω => O r.1 ω ∧ (∀ v : V, A v (r.2 v) ω) ∧ ¬ T ω
    let leftCoeff : Raw → ℝ :=
      fun r =>
        if ∃ ω : experiment.PrioritySample, Cell r ω then
          (Finset.univ : Finset V).sum
            (fun v => Real.log ((coordinateSupport r.1 v).card : ℝ))
        else 0
    let rightCoeff : Raw → ℝ :=
      fun r =>
        if ∃ ω : experiment.PrioritySample, Cell r ω then
          (Finset.univ : Finset V).sum
            (fun v =>
              if r.2 v = ∅ then 0 else Real.log ((r.2 v).card : ℝ))
        else 0
    have hCellDec : ∀ r : Raw, DecidablePred (Cell r) := by
      intro r
      infer_instance
    letI : ∀ r : Raw, DecidablePred (Cell r) := hCellDec
    have allAfinite : ∀ S : V → Finset (Finset V),
        experiment.eventFiniteComparison
          (fun ω => ∀ v : V, A v (S v) ω) := by
      intro S
      let P : Finset V → experiment.PrioritySample → Prop :=
        fun s ω => ∀ v ∈ s, A v (S v) ω
      have hP : ∀ s : Finset V, experiment.eventFiniteComparison (P s) := by
        intro s
        refine Finset.induction_on s ?base ?step
        · have htrue :
            experiment.eventFiniteComparison
              (fun ω => experiment.priority ω anchor = experiment.priority ω anchor) :=
            experiment.event_priority_eq_priority anchor anchor
          have hnotfalse :
            experiment.eventFiniteComparison (fun _ : experiment.PrioritySample => True) := by
            convert experiment.event_union
                (fun ω => experiment.priority ω anchor = experiment.priority ω anchor)
                (fun _ : experiment.PrioritySample => False) htrue
                (by
                  convert experiment.event_compl
                    (fun ω => experiment.priority ω anchor = experiment.priority ω anchor)
                    htrue using 1
                  ext ω
                  simp) using 1
            ext ω
            simp
          convert hnotfalse using 1
          ext ω
          simp [P]
        · intro a s has ih
          have hI := experiment.event_inter
            (fun ω => A a (S a) ω) (P s)
            (hAfinite a (S a)) ih
          convert hI using 1
          ext ω
          constructor
          · intro h
            constructor
            · exact h a (by simp)
            · intro v hv
              exact h v (by simp [hv])
          · rintro ⟨ha, hs⟩ v hv
            rcases (by simpa [Finset.mem_insert] using hv : v = a ∨ v ∈ s) with rfl | hvs
            · exact ha
            · exact hs v hvs
      simpa [P] using hP Finset.univ
    have hCellFinite : ∀ r : Raw, experiment.eventFiniteComparison (Cell r) := by
      intro r
      have hOA := experiment.event_inter (O r.1)
        (fun ω => ∀ v : V, A v (r.2 v) ω)
        (hOfinite r.1) (allAfinite r.2)
      have hnotT := experiment.event_compl T hTfinite
      convert experiment.event_inter
        (fun ω => O r.1 ω ∧ ∀ v : V, A v (r.2 v) ω)
        (fun ω => ¬ T ω) hOA hnotT using 1
      ext ω
      constructor
      · intro h
        exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      · intro h
        exact ⟨h.1.1, h.1.2, h.2⟩
    have hcoeff : ∀ r : Raw, leftCoeff r ≤ rightCoeff r := by
      intro r
      by_cases hw : ∃ ω : experiment.PrioritySample, Cell r ω
      · rcases hw with ⟨ω, hcell⟩
        dsimp [leftCoeff, rightCoeff]
        rw [if_pos ⟨ω, hcell⟩, if_pos ⟨ω, hcell⟩]
        refine Finset.sum_le_sum ?_
        intro v hv
        have hnotie : ∀ u w : V, u ≠ w →
            experiment.priority ω u ≠ experiment.priority ω w := by
          intro u w huw ht
          exact hcell.2.2 ⟨⟨(u, w), huw⟩, by simp [tieRaw], by simpa [tieU, tieW] using ht⟩
        have hρ : experiment.priorityOrdering ω = r.1 :=
          (hOiff r.1 ω).mp hcell.1
        have hcomp :=
          LuriaCoordinateSupportTieFreeAvailableComparison (V := V) (H := H)
            (X := X) (k := k) (d := d) (huniform := huniform)
            (hregular := hregular) available experiment r.1 ω v hρ hnotie
        have hsupport_pos : 0 < (coordinateSupport r.1 v).card := by
          have hmem : (available X).matchingEdge v ∈ coordinateSupport r.1 v := by
            change (available X).matchingEdge v ∈
              ((Finset.univ :
                  Finset {Y : Finset (Finset V) // HypergraphPerfectMatching H Y}).filter
                (fun Y =>
                  ∀ u : V, (r.1 u).val < (r.1 v).val →
                    (available Y).matchingEdge u = (available X).matchingEdge u)).image
                (fun Y => (available Y).matchingEdge v)
            refine Finset.mem_image.mpr ?_
            refine ⟨X, ?_, rfl⟩
            simp
          exact Finset.card_pos.mpr ⟨(available X).matchingEdge v, hmem⟩
        rcases (hAiff v (r.2 v) ω).mp (hcell.2.1 v) with hnotfirst | hfirst
        · have hle_one : (coordinateSupport r.1 v).card ≤ 1 := (hcomp.2 hnotfirst.1).1
          have hS : r.2 v = ∅ := hnotfirst.2
          have hlog_le_one :
              Real.log ((coordinateSupport r.1 v).card : ℝ) ≤
                Real.log (1 : ℝ) := by
            exact Real.log_le_log (Nat.cast_pos.mpr hsupport_pos)
              (by exact_mod_cast hle_one)
          simpa [hS] using hlog_le_one
        · have hfirst' := hfirst.1
          have hS : (available X).availableEdges (experiment.priority ω) v = r.2 v :=
            hfirst.2
          have hcard_le :
              (coordinateSupport r.1 v).card ≤ (r.2 v).card := by
            have hcount := (available X).availableCount_eq_card_of_first
              (experiment.priority ω) v hfirst'
            have hle := (hcomp.1 hfirst').2
            simpa [hcount, hS] using hle
          have hSne : r.2 v ≠ ∅ := by
            intro hEmpty
            have hmem := (available X).matchingEdge_available_of_first
              (experiment.priority ω) v hfirst'
            simpa [hS, hEmpty] using hmem
          have hSpos : 0 < (r.2 v).card := Finset.card_pos.mpr
            (Finset.nonempty_iff_ne_empty.mpr hSne)
          have hlog_le :
              Real.log ((coordinateSupport r.1 v).card : ℝ) ≤
                Real.log ((r.2 v).card : ℝ) := by
            exact Real.log_le_log (Nat.cast_pos.mpr hsupport_pos)
              (by exact_mod_cast hcard_le)
          simpa [hSne] using hlog_le
      · simp [leftCoeff, rightCoeff, hw]
    have hleft_repr : ∀ ω : experiment.PrioritySample, ¬ T ω →
        (Finset.univ : Finset Raw).sum
            (fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0) =
          (Finset.univ : Finset V).sum
            (fun v =>
              Real.log
                ((coordinateSupport (experiment.priorityOrdering ω) v).card : ℝ)) := by
      intro ω hnotT
      let r0 : Raw :=
        (experiment.priorityOrdering ω,
          fun v =>
            if (available X).firstInMatchingEdge (experiment.priority ω) v then
              (available X).availableEdges (experiment.priority ω) v
            else ∅)
      have hcell0 : Cell r0 ω := by
        refine ⟨?_, ?_, hnotT⟩
        · exact (hOiff (experiment.priorityOrdering ω) ω).mpr rfl
        · intro v
          by_cases hfirst : (available X).firstInMatchingEdge (experiment.priority ω) v
          · simpa [r0, hfirst] using
              (hAiff v ((available X).availableEdges (experiment.priority ω) v) ω).mpr
                (Or.inr ⟨hfirst, rfl⟩)
          · simpa [r0, hfirst] using
              (hAiff v ∅ ω).mpr (Or.inl ⟨hfirst, rfl⟩)
      have hsingle := Finset.sum_eq_single r0
        (fun r _hr hne => by
          have hnot : ¬ Cell r ω := by
            intro hc
            apply hne
            refine Prod.ext ?_ ?_
            · exact ((hOiff r.1 ω).mp hc.1).symm
            · funext v
              by_cases hfirst : (available X).firstInMatchingEdge (experiment.priority ω) v
              · rcases (hAiff v (r.2 v) ω).mp (hc.2.1 v) with hn | hf
                · exact False.elim (hn.1 hfirst)
                · simpa [r0, hfirst] using hf.2.symm
              · rcases (hAiff v (r.2 v) ω).mp (hc.2.1 v) with hn | hf
                · simpa [r0, hfirst] using hn.2
                · exact False.elim (hfirst hf.1)
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset Raw))
        (f := fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0)
      have hw0 : ∃ ω : experiment.PrioritySample, Cell r0 ω := ⟨ω, hcell0⟩
      have hsingle' :
          (Finset.univ : Finset Raw).sum
              (fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0) =
            leftCoeff r0 := by
        simpa [hcell0] using hsingle
      rw [hsingle']
      simp [leftCoeff, r0, hw0]
    have hright_repr : ∀ ω : experiment.PrioritySample, ¬ T ω →
        (Finset.univ : Finset Raw).sum
            (fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0) =
          (Finset.univ : Finset V).sum
            (fun v =>
              Real.log
                ((available X).availableCount (experiment.priority ω) v : ℝ)) := by
      intro ω hnotT
      let r0 : Raw :=
        (experiment.priorityOrdering ω,
          fun v =>
            if (available X).firstInMatchingEdge (experiment.priority ω) v then
              (available X).availableEdges (experiment.priority ω) v
            else ∅)
      have hcell0 : Cell r0 ω := by
        refine ⟨?_, ?_, hnotT⟩
        · exact (hOiff (experiment.priorityOrdering ω) ω).mpr rfl
        · intro v
          by_cases hfirst : (available X).firstInMatchingEdge (experiment.priority ω) v
          · simpa [r0, hfirst] using
              (hAiff v ((available X).availableEdges (experiment.priority ω) v) ω).mpr
                (Or.inr ⟨hfirst, rfl⟩)
          · simpa [r0, hfirst] using
              (hAiff v ∅ ω).mpr (Or.inl ⟨hfirst, rfl⟩)
      have hsingle := Finset.sum_eq_single r0
        (fun r _hr hne => by
          have hnot : ¬ Cell r ω := by
            intro hc
            apply hne
            refine Prod.ext ?_ ?_
            · exact ((hOiff r.1 ω).mp hc.1).symm
            · funext v
              by_cases hfirst : (available X).firstInMatchingEdge (experiment.priority ω) v
              · rcases (hAiff v (r.2 v) ω).mp (hc.2.1 v) with hn | hf
                · exact False.elim (hn.1 hfirst)
                · simpa [r0, hfirst] using hf.2.symm
              · rcases (hAiff v (r.2 v) ω).mp (hc.2.1 v) with hn | hf
                · simpa [r0, hfirst] using hn.2
                · exact False.elim (hfirst hf.1)
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset Raw))
        (f := fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0)
      have hw0 : ∃ ω : experiment.PrioritySample, Cell r0 ω := ⟨ω, hcell0⟩
      have hsingle' :
          (Finset.univ : Finset Raw).sum
              (fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0) =
            rightCoeff r0 := by
        simpa [hcell0] using hsingle
      have hpoint :
          (Finset.univ : Finset V).sum
              (fun v =>
                if r0.2 v = ∅ then 0 else Real.log ((r0.2 v).card : ℝ)) =
            (Finset.univ : Finset V).sum
              (fun v =>
                Real.log
                  ((available X).availableCount (experiment.priority ω) v : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro v hv
        by_cases hfirst : (available X).firstInMatchingEdge (experiment.priority ω) v
        · have hcount := (available X).availableCount_eq_card_of_first
            (experiment.priority ω) v hfirst
          have hSne : (available X).availableEdges (experiment.priority ω) v ≠ ∅ := by
            intro hEmpty
            have hmem := (available X).matchingEdge_available_of_first
              (experiment.priority ω) v hfirst
            simpa [hEmpty] using hmem
          simp [r0, hfirst, hSne, hcount]
        · have hcount := (available X).availableCount_eq_one_of_not_first
            (experiment.priority ω) v hfirst
          simp [r0, hfirst, hcount]
      rw [hsingle']
      simp [rightCoeff, hw0]
      exact hpoint
    have hleft_congr :
        experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((coordinateSupport (experiment.priorityOrdering ω) v).card : ℝ))) =
          experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset Raw).sum
                (fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0)) := by
      refine experiment.unconditionalExpectation_congr_of_event_null T hTfinite hTnull _ _ ?_
      intro ω hnotTω
      exact (hleft_repr ω hnotTω).symm
    have hright_congr :
        experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((available X).availableCount (experiment.priority ω) v : ℝ))) =
          experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset Raw).sum
                (fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0)) := by
      refine experiment.unconditionalExpectation_congr_of_event_null T hTfinite hTnull _ _ ?_
      intro ω hnotTω
      exact (hright_repr ω hnotTω).symm
    let rawEquiv : Raw ≃ Fin (Fintype.card Raw) := Fintype.equivFin Raw
    let leftCoeffFin : Fin (Fintype.card Raw) → ℝ :=
      fun i => leftCoeff (rawEquiv.symm i)
    let rightCoeffFin : Fin (Fintype.card Raw) → ℝ :=
      fun i => rightCoeff (rawEquiv.symm i)
    let CellFin : Fin (Fintype.card Raw) → experiment.PrioritySample → Prop :=
      fun i => Cell (rawEquiv.symm i)
    have hCellFinDec : ∀ i : Fin (Fintype.card Raw), DecidablePred (CellFin i) := by
      intro i
      infer_instance
    letI : ∀ i : Fin (Fintype.card Raw), DecidablePred (CellFin i) := hCellFinDec
    have hCellFinFinite : ∀ i : Fin (Fintype.card Raw),
        experiment.eventFiniteComparison (CellFin i) := by
      intro i
      exact hCellFinite (rawEquiv.symm i)
    have hcoeffFin : ∀ i : Fin (Fintype.card Raw), leftCoeffFin i ≤ rightCoeffFin i := by
      intro i
      exact hcoeff (rawEquiv.symm i)
    have hleft_fin :
        experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset Raw).sum
                (fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0)) =
          experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset (Fin (Fintype.card Raw))).sum
                (fun i => leftCoeffFin i * if CellFin i ω then (1 : ℝ) else 0)) := by
      congr
      funext ω
      exact Fintype.sum_equiv rawEquiv
        (fun r => leftCoeff r * if Cell r ω then (1 : ℝ) else 0)
        (fun i => leftCoeffFin i * if CellFin i ω then (1 : ℝ) else 0)
        (fun r => by simp [leftCoeffFin, CellFin])
    have hright_fin :
        experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset Raw).sum
                (fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0)) =
          experiment.unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset (Fin (Fintype.card Raw))).sum
                (fun i => rightCoeffFin i * if CellFin i ω then (1 : ℝ) else 0)) := by
      congr
      funext ω
      exact Fintype.sum_equiv rawEquiv
        (fun r => rightCoeff r * if Cell r ω then (1 : ℝ) else 0)
        (fun i => rightCoeffFin i * if CellFin i ω then (1 : ℝ) else 0)
        (fun r => by simp [rightCoeffFin, CellFin])
    rw [hleft_congr, hright_congr, hleft_fin, hright_fin]
    exact LuriaPriorityExperimentFiniteLinearCombinationMono (V := V) (H := H)
      (X := X) (k := k) (d := d) (huniform := huniform) (hregular := hregular)
      (available := available X) experiment (Fin (Fintype.card Raw))
      leftCoeffFin rightCoeffFin CellFin hCellFinFinite hcoeffFin
  · have hsub : IsEmpty V := not_nonempty_iff.mp hV
    haveI := hsub
    simp

end EntropyMethodsFormalization
