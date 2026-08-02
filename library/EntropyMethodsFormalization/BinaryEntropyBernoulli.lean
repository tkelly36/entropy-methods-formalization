import EntropyMethodsFormalization.BernoulliLaw
import EntropyMethodsFormalization.BinaryEntropy
import EntropyMethodsFormalization.FiniteEntropy

namespace EntropyMethodsFormalization

-- [TABLET NODE: BinaryEntropyBernoulli]
theorem BinaryEntropyBernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteEntropy (BernoulliLaw p hp0 hp1) = BinaryEntropy p ∧
      BinaryEntropy p = -p * Real.log p - (1 - p) * Real.log (1 - p) := by
-- BODY
  constructor
  · by_cases hp : p = 0
    · simp [FiniteEntropy, BinaryEntropy, BernoulliLaw, hp]
    by_cases hq : 1 - p = 0
    · have hpone : p = 1 := by
        linarith
      simp [FiniteEntropy, BinaryEntropy, BernoulliLaw, hpone]
    · have hq' : ¬ 1 + -p = 0 := by
        intro h
        apply hq
        linarith
      simp [FiniteEntropy, BinaryEntropy, BernoulliLaw, hp, hq', sub_eq_add_neg]
  · rfl

end EntropyMethodsFormalization
