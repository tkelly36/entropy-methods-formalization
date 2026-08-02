import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteEntropySubsingleton]
theorem FiniteEntropySubsingleton {S : Type*} [Fintype S] [Subsingleton S]
    (p : FiniteProbabilityLaw S) : FiniteEntropy p = 0 := by
-- BODY
  classical
  cases isEmpty_or_nonempty S with
  | inl hEmpty =>
      simp [FiniteEntropy]
  | inr hNonempty =>
      have hmass_one : ∀ s : S, p.mass s = 1 := by
        intro s
        have hsum_single : (Finset.univ : Finset S).sum p.mass = p.mass s := by
          refine Finset.sum_eq_single s ?_ ?_
          · intro t ht hts
            exact (hts (Subsingleton.elim t s)).elim
          · intro hs
            exact (hs (Finset.mem_univ s)).elim
        rw [← hsum_single, p.total]
      unfold FiniteEntropy
      calc
        (Finset.univ : Finset S).sum
            (fun s => if p.mass s = 0 then 0 else -p.mass s * Real.log (p.mass s)) =
            (Finset.univ : Finset S).sum (fun _ => 0) := by
          refine Finset.sum_congr rfl ?_
          intro s hs
          simp [hmass_one s]
        _ = 0 := by simp

end EntropyMethodsFormalization
