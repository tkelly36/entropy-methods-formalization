import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FinitePushforwardComp]
theorem FinitePushforwardComp {S T U : Type*} [Fintype S] [Fintype T] [Fintype U]
    (p : FiniteProbabilityLaw S) (f : S → T) (g : T → U) :
    FinitePushforward (FinitePushforward p f) g =
      FinitePushforward p (fun s => g (f s)) := by
-- BODY
  classical
  unfold FinitePushforward
  simp only [FiniteProbabilityLaw.mk.injEq]
  funext u
  rw [Finset.sum_filter]
  conv_lhs =>
    arg 2
    intro t
    rw [Finset.sum_filter]
  calc
    (∑ t, if g t = u then ∑ a, if f a = t then p.mass a else 0 else 0) =
        ∑ t : T, ∑ s : S, if f s = t ∧ g t = u then p.mass s else 0 := by
      refine Finset.sum_congr rfl ?_
      intro t ht
      by_cases hgt : g t = u
      · simp [hgt]
      · simp [hgt]
    _ = ∑ s : S, ∑ t : T, if f s = t ∧ g t = u then p.mass s else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ s : S, if g (f s) = u then p.mass s else 0 := by
      refine Finset.sum_congr rfl ?_
      intro s hs
      by_cases hgu : g (f s) = u
      · rw [if_pos hgu]
        calc
          (∑ t : T, if f s = t ∧ g t = u then p.mass s else 0) =
              (if f s = f s ∧ g (f s) = u then p.mass s else 0) := by
            refine Finset.sum_eq_single
              (s := (Finset.univ : Finset T))
              (f := fun t : T => if f s = t ∧ g t = u then p.mass s else 0)
              (f s) ?_ ?_
            · intro t ht hne
              have hfst : f s ≠ t := by exact fun h => hne h.symm
              simp [hfst]
            · intro hnot
              exact (hnot (by simp)).elim
          _ = p.mass s := by simp [hgu]
      · rw [if_neg hgu]
        refine Finset.sum_eq_zero ?_
        intro t ht
        by_cases hfst : f s = t
        · have hgt : g t ≠ u := by
            intro hgt
            apply hgu
            simpa [hfst] using hgt
          simp [hfst, hgt]
        · simp [hfst]
    _ = ((Finset.univ : Finset S).filter (fun s => g (f s) = u)).sum p.mass := by
      rw [Finset.sum_filter]

end EntropyMethodsFormalization
