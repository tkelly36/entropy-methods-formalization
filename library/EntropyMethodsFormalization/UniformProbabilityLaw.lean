import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: UniformProbabilityLaw]
noncomputable def UniformProbabilityLaw (S : Type*) [Fintype S] [Nonempty S] :
    FiniteProbabilityLaw S where
-- BODY
  mass _ := ((Fintype.card S : ℝ)⁻¹)
  nonneg _ := by
    exact inv_nonneg.mpr (Nat.cast_nonneg _)
  total := by
    classical
    rw [Finset.sum_const, Finset.card_univ]
    norm_num [nsmul_eq_mul]

end EntropyMethodsFormalization
