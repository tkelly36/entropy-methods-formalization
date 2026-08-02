import EntropyMethodsFormalization.ConditioningReducesEntropyLeft
import EntropyMethodsFormalization.ConditioningReducesEntropyRight
import EntropyMethodsFormalization.EntropyDefectRelativeEntropy
import EntropyMethodsFormalization.EntropyPairChainRule
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalIndependence
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteMarginalLeft
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FinitePairIndependence
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.RelativeEntropyNonnegative

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditioningReducesEntropy]
theorem ConditioningReducesEntropy {S T U : Type*}
    [Fintype S] [Fintype T] [Fintype U]
    (p : FiniteProbabilityLaw (S × (T × U))) :
    FiniteConditionalEntropy p ≤
      FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ∧
    FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ≤
      FiniteEntropy (FiniteMarginalLeft p) ∧
    (FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) =
        FiniteEntropy (FiniteMarginalLeft p) ↔
      FinitePairIndependence (FinitePushforward p (fun x => (x.1, x.2.1)))) ∧
    (FiniteConditionalEntropy p =
        FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ↔
      FiniteConditionalIndependence p) := by
-- BODY
  exact ⟨(ConditioningReducesEntropyLeft p).1,
    (ConditioningReducesEntropyRight p).1,
    (ConditioningReducesEntropyRight p).2,
    (ConditioningReducesEntropyLeft p).2⟩

end EntropyMethodsFormalization
