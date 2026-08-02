import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: PushforwardAbsolutelyContinuous]
theorem PushforwardAbsolutelyContinuous {S T : Type*} [Fintype S] [Fintype T]
    (q p : FiniteProbabilityLaw S) (h : AbsolutelyContinuous q p)
    (f : S → T) :
    AbsolutelyContinuous (FinitePushforward q f) (FinitePushforward p f) := by
-- BODY
  classical
  unfold AbsolutelyContinuous at h ⊢
  intro t hpt
  have hp_fiber_zero :
      ∀ s ∈ (Finset.univ : Finset S).filter (fun s => f s = t), p.mass s = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset S).filter (fun s => f s = t))
      (f := p.mass)
      (by intro s hs; exact p.nonneg s)).1
    exact hall (by simpa [FinitePushforward] using hpt)
  have hq_fiber_zero :
      ∀ s ∈ (Finset.univ : Finset S).filter (fun s => f s = t), q.mass s = 0 := by
    intro s hs
    exact h s (hp_fiber_zero s hs)
  have hsum :
      ((Finset.univ : Finset S).filter (fun s => f s = t)).sum q.mass = 0 := by
    exact Finset.sum_eq_zero hq_fiber_zero
  simpa [FinitePushforward] using hsum

end EntropyMethodsFormalization
