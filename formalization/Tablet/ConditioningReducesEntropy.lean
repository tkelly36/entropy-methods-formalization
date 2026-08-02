import Tablet.ConditioningReducesEntropyLeft
import Tablet.ConditioningReducesEntropyRight
import Tablet.EntropyDefectRelativeEntropy
import Tablet.EntropyPairChainRule
import Tablet.FiniteConditionalEntropy
import Tablet.FiniteConditionalIndependence
import Tablet.FiniteConditionalMass
import Tablet.FiniteMarginalLeft
import Tablet.FiniteMarginalRight
import Tablet.FinitePairIndependence
import Tablet.FiniteProbabilityLaw
import Tablet.FinitePushforward
import Tablet.RelativeEntropyNonnegative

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
