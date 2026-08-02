import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: BernoulliLaw]
noncomputable def BernoulliLaw (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FiniteProbabilityLaw Bool :=
-- BODY
  { mass := fun b => if b then p else 1 - p
    nonneg := by
      intro b
      by_cases hb : b
      · simp [hb, hp0]
      · simp [hb, sub_nonneg.mpr hp1]
    total := by
      simp }

end EntropyMethodsFormalization
