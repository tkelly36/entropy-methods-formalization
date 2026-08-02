import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EntropyMethodsFormalization.EntropyDeterministicMap
import EntropyMethodsFormalization.EntropyRangeBound
import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphMaxCodegree
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.HypergraphPerfectMatchingCount
import EntropyMethodsFormalization.LuriaAvailableEdgesConstruction
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaAvailableEdgeBound
import EntropyMethodsFormalization.LuriaBadEdgeCount
import EntropyMethodsFormalization.LuriaCoordinateSupportAvailableBridge
import EntropyMethodsFormalization.LuriaExpectedLogAvailableCountBound
import EntropyMethodsFormalization.LuriaExpectedLogAvailableCountIntegralBound
import EntropyMethodsFormalization.LuriaFirstConditionedExpectationNormalForm
import EntropyMethodsFormalization.LuriaIndependentUniformPriorities
import EntropyMethodsFormalization.LuriaPriorityExperiment
import EntropyMethodsFormalization.LuriaPriorityExperimentConstruction
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaVertexBadIntegralAggregation
import EntropyMethodsFormalization.RandomisedChainRuleCoordinateSupports

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaEntropyIntegralBound]
theorem LuriaEntropyIntegralBound {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (k d Δ : ℕ)
    (hk : 2 ≤ k)
    (huniform : HypergraphKUniform H k)
    (hregular : HypergraphDRegular H d)
    (hcodeg : HypergraphMaxCodegree H = Δ)
    (hMpos : 0 < HypergraphPerfectMatchingCount H) :
    Real.log (HypergraphPerfectMatchingCount H : ℝ) ≤
      (Fintype.card V : ℝ) *
        ∫ t in (0 : ℝ)..1,
          t ^ (k - 1) *
            Real.log
              (1 + (d : ℝ) * t ^ (k * (k - 1)) +
                (Nat.choose k 2 : ℝ) * (Δ : ℝ)) := by
-- BODY
  classical
  have hPM_nonempty :
      Nonempty {X : Finset (Finset V) // HypergraphPerfectMatching H X} := by
    have hcard_pos :
        0 < ((H.edges.powerset).filter fun X => HypergraphPerfectMatching H X).card := by
      simpa [HypergraphPerfectMatchingCount] using hMpos
    rcases Finset.card_pos.mp hcard_pos with ⟨X, hX⟩
    exact ⟨⟨X, (Finset.mem_filter.mp hX).2⟩⟩
  letI : Nonempty {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
    hPM_nonempty
  let available :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        LuriaAvailableEdges H X :=
    fun X => Classical.choice (LuriaAvailableEdgesConstruction H X.1 X.2)
  let experiment :=
    fun X =>
      (Classical.choice
        (LuriaPriorityExperimentConstruction.{_, 0} H X.1 k d huniform hregular X.2
          (available X))).1
  have horderLaw : ∀ X, (experiment X).priorityOrderingLaw =
      LuriaProductCubePriorityOrderingLaw := by
    intro X
    exact
      (Classical.choice
        (LuriaPriorityExperimentConstruction.{_, 0} H X.1 k d huniform hregular X.2
          (available X))).2
  have hkpos : 0 < k := lt_of_lt_of_le (by norm_num : 0 < 2) hk
  let matchingLaw :
      FiniteProbabilityLaw
        {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
    UniformProbabilityLaw
      {X : Finset (Finset V) // HypergraphPerfectMatching H X}
  let targetIntegral : ℝ :=
    (Fintype.card V : ℝ) *
      ∫ t in (0 : ℝ)..1,
        t ^ (k - 1) *
          Real.log
            (1 + (d : ℝ) * t ^ (k * (k - 1)) +
              (Nat.choose k 2 : ℝ) * (Δ : ℝ))
  have hbridge :
      Real.log (HypergraphPerfectMatchingCount H : ℝ) ≤
        (Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X =>
            matchingLaw.mass X *
              (Finset.univ : Finset V).sum
                (fun v =>
                  (experiment X).unconditionalExpectation
                    (fun ω =>
                      Real.log
                        ((available X).availableCount
                          ((experiment X).priority ω) v : ℝ)))) := by
    simpa [available, experiment, matchingLaw] using
      LuriaCoordinateSupportAvailableBridge (H := H) (k := k) (d := d)
        (huniform := huniform) (hkpos := hkpos) (hregular := hregular)
        (available := available) (experiment := experiment)
        (orderLaw := LuriaProductCubePriorityOrderingLaw)
        (horderLaw := horderLaw)
  have hperX :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        (Finset.univ : Finset V).sum
            (fun v =>
              (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) ≤
          targetIntegral := by
    intro X
    let b : V → ℕ := fun v =>
      (LuriaBadEdgesThrough H X v).card
    let C : ℕ := Nat.choose k 2 * Δ
    have hbad_nat :
        ((Finset.univ : Finset V).sum fun v =>
          (LuriaBadEdgesThrough H X v).card) ≤
          Fintype.card V * Nat.choose k 2 * Δ :=
      (LuriaBadEdgeCount H X.1 k Δ huniform X.2 hcodeg).2
    have hbad_real : (((Finset.univ : Finset V).sum fun v => b v : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) * (C : ℝ) := by
      have hbad_nat' :
          ((Finset.univ : Finset V).sum fun v => b v) ≤ Fintype.card V * C := by
        simpa [b, C, Nat.mul_assoc] using hbad_nat
      exact_mod_cast hbad_nat'
    have hvertex_integrals :
        (Finset.univ : Finset V).sum
            (fun v =>
              ∫ t in (0 : ℝ)..1,
                t ^ (k - 1) *
                  Real.log
                    (1 + (b v : ℝ) +
                      (d : ℝ) * t ^ (k * (k - 1)))) ≤
          targetIntegral := by
      have hagg :=
        LuriaVertexBadIntegralAggregation (V := V) k d C b hbad_real
      simpa [targetIntegral, b, C, add_assoc, add_comm, add_left_comm,
        mul_assoc] using hagg
    have hsum_expected_le :
        (Finset.univ : Finset V).sum
            (fun v =>
              (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) ≤
          (Finset.univ : Finset V).sum
            (fun v =>
              ∫ t in (0 : ℝ)..1,
                t ^ (k - 1) *
                  Real.log
                    (1 + (b v : ℝ) +
                      (d : ℝ) * t ^ (k * (k - 1)))) := by
      refine Finset.sum_le_sum ?_
      intro v hv
      calc
        (experiment X).unconditionalExpectation
              (fun ω =>
                Real.log
                  ((available X).availableCount
                    ((experiment X).priority ω) v : ℝ))
            =
          ∫ t in (0 : ℝ)..1,
            (experiment X).conditionalExpectationGivenAlpha v t
              (fun ω =>
                Real.log
                  ((available X).availableCount
                    ((experiment X).priority ω) v : ℝ)) := by
              exact (experiment X).expectedLogAvailableCount_eq_integral v
        _ ≤
          ∫ t in (0 : ℝ)..1,
            t ^ (k - 1) *
              Real.log
                (1 + (b v : ℝ) +
                  (d : ℝ) * t ^ (k * (k - 1))) := by
              have hvbound :=
                LuriaExpectedLogAvailableCountIntegralBound
                  (H := H) (X := X.1) (k := k) (d := d) (hk := hk)
                  (huniform := huniform) (hregular := hregular)
                  (hmatching := X.2) (available := available X)
                  (experiment := experiment X) v
              simpa [b, add_assoc, add_comm, add_left_comm] using hvbound
    exact hsum_expected_le.trans hvertex_integrals
  have haverage :
      (Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X =>
            matchingLaw.mass X *
              (Finset.univ : Finset V).sum
                (fun v =>
                  (experiment X).unconditionalExpectation
                    (fun ω =>
                      Real.log
                        ((available X).availableCount
                          ((experiment X).priority ω) v : ℝ)))) ≤
        targetIntegral := by
    calc
      (Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X =>
            matchingLaw.mass X *
              (Finset.univ : Finset V).sum
                (fun v =>
                  (experiment X).unconditionalExpectation
                    (fun ω =>
                      Real.log
                        ((available X).availableCount
                          ((experiment X).priority ω) v : ℝ))))
          ≤
        (Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X => matchingLaw.mass X * targetIntegral) := by
            refine Finset.sum_le_sum ?_
            intro X hX
            exact mul_le_mul_of_nonneg_left (hperX X) (matchingLaw.nonneg X)
      _ = targetIntegral := by
            have htotal :
                (Finset.univ :
                  Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
                    matchingLaw.mass = 1 := matchingLaw.total
            calc
              (Finset.univ :
                Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
                (fun X => matchingLaw.mass X * targetIntegral)
                  =
                ((Finset.univ :
                  Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
                    matchingLaw.mass) * targetIntegral := by
                      rw [Finset.sum_mul]
              _ = targetIntegral := by
                      rw [htotal, one_mul]
  exact hbridge.trans haverage

end EntropyMethodsFormalization
