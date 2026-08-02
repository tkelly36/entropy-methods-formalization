import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaAvailableEdgeBound
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaAvailableFiniteComparisonSupport
import EntropyMethodsFormalization.LuriaBadEdgesThrough
import EntropyMethodsFormalization.FiniteLogJensen
import EntropyMethodsFormalization.LuriaPriorityExperiment

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaExpectedLogAvailableCountBound]
theorem LuriaExpectedLogAvailableCountBound {V : Type*} [Fintype V]
    [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k d : ℕ)
    (hk : 2 ≤ k)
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
    ∀ v : V, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      experiment.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log
            (available.availableCount (experiment.priority ω) v : ℝ)) ≤
        t ^ (k - 1) *
          Real.log
            (1 + ((LuriaBadEdgesThrough H
              (⟨X, hmatching⟩ :
                {X : Finset (Finset V) // HypergraphPerfectMatching H X})
              v).card : ℝ) +
              (d : ℝ) * t ^ (k * (k - 1))) := by
-- BODY
  classical
  have _hk_public_hypothesis_is_kept : 2 ≤ k := hk
  intro v t ht0 ht1
  let p : ℝ := experiment.firstEventProbability v t
  let R : ℝ :=
    1 + ((LuriaBadEdgesThrough H
      (⟨X, hmatching⟩ :
        {X : Finset (Finset V) // HypergraphPerfectMatching H X})
      v).card : ℝ) +
      (d : ℝ) * t ^ (k * (k - 1))
  have hAvail := LuriaAvailableEdgeBound H X k d huniform hregular hmatching
    available experiment
  have hp_eq : p = t ^ (k - 1) := by
    dsimp [p]
    exact hAvail.1 v t ht0 ht1
  have hp_nonneg : 0 ≤ p := by
    rw [hp_eq]
    exact pow_nonneg ht0 _
  have hsplit :
      experiment.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log
            (available.availableCount (experiment.priority ω) v : ℝ)) =
        p *
            experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun ω => Real.log
                (available.availableCount (experiment.priority ω) v : ℝ)) +
          (1 - p) * 0 := by
    simpa [p] using experiment.conditionalExpectationGivenAlpha_split_first v t
  by_cases hp_pos : 0 < p
  · let A : Finset (Finset V) → experiment.PrioritySample → Prop :=
      fun S ω => available.availableEdges (experiment.priority ω) v = S
    have hA_event : ∀ S : Finset (Finset V), experiment.eventFiniteComparison (A S) := by
      intro S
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
        · let B : experiment.PrioritySample → Prop := fun ω => (0 : ℝ) = 0
          have hB : experiment.eventFiniteComparison B := by
            simpa [B] using experiment.event_priority_eq_priority v v
          convert hB using 1
          funext ω
          simp [B]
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
    let enc : Finset (Finset V) ≃ Fin (Fintype.card (Finset (Finset V))) := Fintype.equivFin (Finset (Finset V))
    let decode : Fin (Fintype.card (Finset (Finset V))) → Finset (Finset V) := fun i => enc.symm i
    let Aidx : Fin (Fintype.card (Finset (Finset V))) → experiment.PrioritySample → Prop :=
      fun i ω => A (decode i) ω
    have hAidx_event : ∀ i : Fin (Fintype.card (Finset (Finset V))), experiment.eventFiniteComparison (Aidx i) := by
      intro i
      exact hA_event (decode i)
    let xval : Fin (Fintype.card (Finset (Finset V))) → ℝ :=
      fun i => if decode i = ∅ then 1 else ((decode i).card : ℝ)
    let w : Fin (Fintype.card (Finset (Finset V))) → ℝ :=
      fun i => experiment.conditionalProbabilityGivenAlphaAndFirst v t (Aidx i)
    have hw_nonneg : ∀ i : Fin (Fintype.card (Finset (Finset V))), 0 ≤ w i := by
      intro i
      dsimp [w]
      exact experiment.conditionalProbabilityGivenAlphaAndFirst_nonnegative v t (Aidx i) (hAidx_event i)
    have hx_pos : ∀ i : Fin (Fintype.card (Finset (Finset V))), 0 < xval i := by
      intro i
      by_cases hS : decode i = ∅
      · simp [xval, hS]
      · have hcard_pos : 0 < (decode i).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hcast : (0 : ℝ) < ((decode i).card : ℝ) := Nat.cast_pos.mpr hcard_pos
        simp [xval, hS, hcast]
    have hx_ge_one : ∀ i : Fin (Fintype.card (Finset (Finset V))), 1 ≤ xval i := by
      intro i
      by_cases hS : decode i = ∅
      · simp [xval, hS]
      · have hcard_pos : 0 < (decode i).card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
        have hcard_ge : (1 : ℝ) ≤ ((decode i).card : ℝ) :=
          (Nat.one_le_cast (α := ℝ)).mpr hcard_pos
        simp [xval, hS, hcard_ge]
    have hsum_indicator :
        ∀ ω : experiment.PrioritySample,
          (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i => (1 : ℝ) * if Aidx i ω then (1 : ℝ) else 0) =
            (1 : ℝ) := by
      intro ω
      let target : Fin (Fintype.card (Finset (Finset V))) := enc (available.availableEdges (experiment.priority ω) v)
      have hsingle := Finset.sum_eq_single target
        (fun i _ hi => by
          have hnot : ¬ Aidx i ω := by
            intro hA
            apply hi
            calc
              i = enc (decode i) := by simp [decode, enc]
              _ = enc (available.availableEdges (experiment.priority ω) v) := by
                rw [← hA]
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))))
        (f := fun i => (1 : ℝ) * if Aidx i ω then (1 : ℝ) else 0)
      simpa [target, Aidx, A, decode, enc] using hsingle
    have htrue_event :
        experiment.eventFiniteComparison (fun _ : experiment.PrioritySample => True) := by
      let B : experiment.PrioritySample → Prop := fun ω => (0 : ℝ) = 0
      have hB : experiment.eventFiniteComparison B := by
        simpa [B] using experiment.event_priority_eq_priority v v
      convert hB using 1
      funext ω
      simp [B]
    have hw_sum : (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum w = 1 := by
      have hlin :=
        experiment.conditionalExpectationGivenAlphaAndFirst_finite_linear_combination
          v t (Fin (Fintype.card (Finset (Finset V)))) (fun _ => (1 : ℝ)) Aidx hAidx_event
      have hconst :
          (fun ω : experiment.PrioritySample =>
              (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                (fun i => (1 : ℝ) * if Aidx i ω then (1 : ℝ) else 0)) =
            (fun _ => (1 : ℝ)) := by
        funext ω
        exact hsum_indicator ω
      have huniv :=
        experiment.conditionalProbabilityGivenAlphaAndFirst_univ v t hp_pos
      have hprob_univ :
          experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun _ : experiment.PrioritySample => (1 : ℝ)) = 1 := by
        have hind :=
          experiment.conditionalProbabilityGivenAlphaAndFirst_eq_expect_indicator
            v t (fun _ : experiment.PrioritySample => True) htrue_event
        calc
          experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun _ : experiment.PrioritySample => (1 : ℝ)) =
            experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun ω => if (fun _ : experiment.PrioritySample => True) ω then (1 : ℝ) else 0) := by
              simp
          _ = experiment.conditionalProbabilityGivenAlphaAndFirst v t
              (fun _ : experiment.PrioritySample => True) := hind.symm
          _ = 1 := huniv
      calc
        (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum w =
            (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i =>
                (1 : ℝ) *
                  experiment.conditionalExpectationGivenAlphaAndFirst v t
                    (fun ω => if Aidx i ω then (1 : ℝ) else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              dsimp [w]
              rw [experiment.conditionalProbabilityGivenAlphaAndFirst_eq_expect_indicator
                v t (Aidx i) (hAidx_event i)]
              ring
        _ =
            experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun ω =>
                (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                  (fun i => (1 : ℝ) * if Aidx i ω then (1 : ℝ) else 0)) := by
              rw [hlin]
        _ =
            experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun _ : experiment.PrioritySample => (1 : ℝ)) := by
              rw [hconst]
        _ = 1 := hprob_univ
    have hlog_point :
        ∀ ω : experiment.PrioritySample,
          Real.log (available.availableCount (experiment.priority ω) v : ℝ) =
            (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i => Real.log (xval i) *
                if Aidx i ω then (1 : ℝ) else 0) := by
      intro ω
      let target : Fin (Fintype.card (Finset (Finset V))) := enc (available.availableEdges (experiment.priority ω) v)
      have hsingle := Finset.sum_eq_single target
        (fun i _ hi => by
          have hnot : ¬ Aidx i ω := by
            intro hA
            apply hi
            calc
              i = enc (decode i) := by simp [decode, enc]
              _ = enc (available.availableEdges (experiment.priority ω) v) := by
                rw [← hA]
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))))
        (f := fun i => Real.log (xval i) * if Aidx i ω then (1 : ℝ) else 0)
      by_cases hfirst : available.firstInMatchingEdge (experiment.priority ω) v
      · have hcount := available.availableCount_eq_card_of_first
          (experiment.priority ω) v hfirst
        have hnonempty : available.availableEdges (experiment.priority ω) v ≠ ∅ := by
          intro hEmpty
          have hmem := available.matchingEdge_available_of_first
            (experiment.priority ω) v hfirst
          simp [hEmpty] at hmem
        rw [hcount]
        simpa [target, Aidx, A, decode, enc, xval, hnonempty] using hsingle.symm
      · have hcount := available.availableCount_eq_one_of_not_first
          (experiment.priority ω) v hfirst
        have hempty : available.availableEdges (experiment.priority ω) v = ∅ := by
          ext f
          constructor
          · intro hf
            exact False.elim
              (hfirst ((available.availableEdges_spec (experiment.priority ω) v f).mp hf).2.2.1)
          · intro hf
            simp at hf
        rw [hcount]
        simpa [target, Aidx, A, decode, enc, xval, hempty] using hsingle.symm
    have hcount_point :
        ∀ ω : experiment.PrioritySample,
          (available.availableCount (experiment.priority ω) v : ℝ) =
            (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i => xval i * if Aidx i ω then (1 : ℝ) else 0) := by
      intro ω
      let target : Fin (Fintype.card (Finset (Finset V))) := enc (available.availableEdges (experiment.priority ω) v)
      have hsingle := Finset.sum_eq_single target
        (fun i _ hi => by
          have hnot : ¬ Aidx i ω := by
            intro hA
            apply hi
            calc
              i = enc (decode i) := by simp [decode, enc]
              _ = enc (available.availableEdges (experiment.priority ω) v) := by
                rw [← hA]
          simp [hnot])
        (by simp)
        (s := (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))))
        (f := fun i => xval i * if Aidx i ω then (1 : ℝ) else 0)
      by_cases hfirst : available.firstInMatchingEdge (experiment.priority ω) v
      · have hcount := available.availableCount_eq_card_of_first
          (experiment.priority ω) v hfirst
        have hnonempty : available.availableEdges (experiment.priority ω) v ≠ ∅ := by
          intro hEmpty
          have hmem := available.matchingEdge_available_of_first
            (experiment.priority ω) v hfirst
          simp [hEmpty] at hmem
        rw [hcount]
        simpa [target, Aidx, A, decode, enc, xval, hnonempty] using hsingle.symm
      · have hcount := available.availableCount_eq_one_of_not_first
          (experiment.priority ω) v hfirst
        have hempty : available.availableEdges (experiment.priority ω) v = ∅ := by
          ext f
          constructor
          · intro hf
            exact False.elim
              (hfirst ((available.availableEdges_spec (experiment.priority ω) v f).mp hf).2.2.1)
          · intro hf
            simp at hf
        rw [hcount]
        simpa [target, Aidx, A, decode, enc, xval, hempty] using hsingle.symm
    have hlog_expect :
        experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => Real.log
              (available.availableCount (experiment.priority ω) v : ℝ)) =
          (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
            (fun i => w i * Real.log (xval i)) := by
      have hlin :=
        experiment.conditionalExpectationGivenAlphaAndFirst_finite_linear_combination
          v t (Fin (Fintype.card (Finset (Finset V)))) (fun i => Real.log (xval i)) Aidx hAidx_event
      have hfun :
          (fun ω : experiment.PrioritySample =>
              Real.log (available.availableCount (experiment.priority ω) v : ℝ)) =
            (fun ω =>
              (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                (fun i => Real.log (xval i) *
                  if Aidx i ω then (1 : ℝ) else 0)) := by
        funext ω
        exact hlog_point ω
      rw [hfun, hlin]
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [w]
      rw [experiment.conditionalProbabilityGivenAlphaAndFirst_eq_expect_indicator
        v t (Aidx i) (hAidx_event i)]
      ring
    have hcount_expect :
        experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => (available.availableCount (experiment.priority ω) v : ℝ)) =
          (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
            (fun i => w i * xval i) := by
      have hlin :=
        experiment.conditionalExpectationGivenAlphaAndFirst_finite_linear_combination
          v t (Fin (Fintype.card (Finset (Finset V)))) xval Aidx hAidx_event
      have hfun :
          (fun ω : experiment.PrioritySample =>
              (available.availableCount (experiment.priority ω) v : ℝ)) =
            (fun ω =>
              (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                (fun i => xval i *
                  if Aidx i ω then (1 : ℝ) else 0)) := by
        funext ω
        exact hcount_point ω
      rw [hfun, hlin]
      refine Finset.sum_congr rfl ?_
      intro i hi
      dsimp [w]
      rw [experiment.conditionalProbabilityGivenAlphaAndFirst_eq_expect_indicator
        v t (Aidx i) (hAidx_event i)]
      ring
    have hJ :
        experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => Real.log
              (available.availableCount (experiment.priority ω) v : ℝ)) ≤
          Real.log
            (experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun ω => (available.availableCount (experiment.priority ω) v : ℝ))) := by
      rw [hlog_expect, hcount_expect]
      simpa [mul_comm] using FiniteLogJensen w xval hw_nonneg hw_sum hx_pos
    have hcount_le_R :
        experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => (available.availableCount (experiment.priority ω) v : ℝ)) ≤ R := by
      rw [← experiment.conditionalExpectedAvailableCount_eq v t]
      exact hAvail.2 v t ht0 ht1 hp_pos
    have hcount_pos :
        0 <
          experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => (available.availableCount (experiment.priority ω) v : ℝ)) := by
      rw [hcount_expect]
      have hone_le :
          (1 : ℝ) ≤
            (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i => w i * xval i) := by
        calc
          (1 : ℝ) = (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum w := by
              rw [hw_sum]
          _ ≤ (Finset.univ : Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i => w i * xval i) := by
              refine Finset.sum_le_sum ?_
              intro i hi
              have hwS := hw_nonneg i
              have hxS := hx_ge_one i
              nlinarith [mul_le_mul_of_nonneg_left hxS hwS]
      linarith
    have hlog_le_Rlog :
        experiment.conditionalExpectationGivenAlphaAndFirst v t
            (fun ω => Real.log
              (available.availableCount (experiment.priority ω) v : ℝ)) ≤
          Real.log R := by
      exact hJ.trans (Real.log_le_log hcount_pos hcount_le_R)
    calc
      experiment.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log
            (available.availableCount (experiment.priority ω) v : ℝ)) =
          p *
            experiment.conditionalExpectationGivenAlphaAndFirst v t
              (fun ω => Real.log
                (available.availableCount (experiment.priority ω) v : ℝ)) := by
            linarith [hsplit]
      _ ≤ p * Real.log R := by
            exact mul_le_mul_of_nonneg_left hlog_le_Rlog hp_nonneg
      _ =
          t ^ (k - 1) *
            Real.log
              (1 + ((LuriaBadEdgesThrough H
                (⟨X, hmatching⟩ :
                  {X : Finset (Finset V) // HypergraphPerfectMatching H X})
                v).card : ℝ) +
                (d : ℝ) * t ^ (k * (k - 1))) := by
            simp [p, R, hp_eq]
  · have hp_zero : p = 0 := le_antisymm (le_of_not_gt hp_pos) hp_nonneg
    calc
      experiment.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log
            (available.availableCount (experiment.priority ω) v : ℝ)) = 0 := by
            rw [hsplit, hp_zero]
            ring
      _ ≤
          t ^ (k - 1) *
            Real.log
              (1 + ((LuriaBadEdgesThrough H
                (⟨X, hmatching⟩ :
                  {X : Finset (Finset V) // HypergraphPerfectMatching H X})
                v).card : ℝ) +
                (d : ℝ) * t ^ (k * (k - 1))) := by
            rw [← hp_eq, hp_zero]
            simp

end EntropyMethodsFormalization
