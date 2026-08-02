import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteRelativeEntropy
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.PushforwardAbsolutelyContinuous
import EntropyMethodsFormalization.RelativeEntropyNonnegative
import EntropyMethodsFormalization.RelativeEntropyFiberDecomposition

namespace EntropyMethodsFormalization

-- [TABLET NODE: DataProcessing]
theorem DataProcessing {S T : Type*} [Fintype S] [Fintype T]
    (q p : FiniteProbabilityLaw S) (h : AbsolutelyContinuous q p)
    (f : S → T) :
    FiniteRelativeEntropy (FinitePushforward q f) (FinitePushforward p f)
      (PushforwardAbsolutelyContinuous q p h f) ≤
    FiniteRelativeEntropy q p h := by
-- BODY
  classical
  obtain ⟨qFiber, pFiber, hFiberAC, _hq_on, _hq_off, _hp_on, _hp_off, hdecomp⟩ :=
    RelativeEntropyFiberDecomposition q p h f
  have hsum_nonneg :
      0 ≤ (Finset.univ : Finset T).sum fun t =>
        if ht : 0 < (FinitePushforward q f).mass t then
          (FinitePushforward q f).mass t *
            FiniteRelativeEntropy (qFiber t) (pFiber t) (hFiberAC t ht)
        else 0 := by
    apply Finset.sum_nonneg
    intro t _htmem
    by_cases ht : 0 < (FinitePushforward q f).mass t
    · rw [dif_pos ht]
      exact mul_nonneg (le_of_lt ht)
        (RelativeEntropyNonnegative (qFiber t) (pFiber t) (hFiberAC t ht)).1
    · rw [dif_neg ht]
  have hdiff_nonneg :
      0 ≤ FiniteRelativeEntropy q p h -
        FiniteRelativeEntropy (FinitePushforward q f) (FinitePushforward p f)
          (PushforwardAbsolutelyContinuous q p h f) := by
    rw [hdecomp]
    exact hsum_nonneg
  linarith

end EntropyMethodsFormalization
