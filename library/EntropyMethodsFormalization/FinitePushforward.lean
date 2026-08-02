import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FinitePushforward]
noncomputable def FinitePushforward {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw S) (f : S → T) : FiniteProbabilityLaw T where
-- BODY
  mass t := by
    classical
    exact (Finset.univ : Finset S).filter (fun s => f s = t) |>.sum p.mass
  nonneg t := by
    exact Finset.sum_nonneg (fun s _ => p.nonneg s)
  total := by
    classical
    simpa [Finset.sum_filter, p.total] using
      (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset S)
        (Finset.univ : Finset T) f p.mass)

end EntropyMethodsFormalization
