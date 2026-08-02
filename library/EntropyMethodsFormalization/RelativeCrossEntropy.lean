import EntropyMethodsFormalization.FiniteCrossEntropy
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FiniteRelativeEntropy

namespace EntropyMethodsFormalization

-- [TABLET NODE: RelativeCrossEntropy]
lemma RelativeCrossEntropy {S : Type*} [Fintype S]
    (q p : FiniteProbabilityLaw S) (h : AbsolutelyContinuous q p) :
    FiniteRelativeEntropy q p h = FiniteCrossEntropy q p h - FiniteEntropy q := by
-- BODY
  unfold FiniteRelativeEntropy FiniteCrossEntropy FiniteEntropy
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro s _hs
  by_cases hq : q.mass s = 0
  · simp [hq]
  · have hq_pos : 0 < q.mass s := lt_of_le_of_ne (q.nonneg s) (Ne.symm hq)
    have hp_ne : p.mass s ≠ 0 := by
      intro hp
      exact hq (h s hp)
    have hp_pos : 0 < p.mass s := lt_of_le_of_ne (p.nonneg s) (Ne.symm hp_ne)
    have hlog : Real.log (q.mass s / p.mass s) =
        Real.log (q.mass s) - Real.log (p.mass s) := by
      rw [Real.log_div hq_pos.ne' hp_pos.ne']
    rw [if_neg hq, if_neg hq, if_neg hq, hlog]
    ring

end EntropyMethodsFormalization
