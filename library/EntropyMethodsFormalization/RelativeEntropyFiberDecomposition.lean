import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FiniteRelativeEntropy
import EntropyMethodsFormalization.PushforwardAbsolutelyContinuous
import Mathlib.Algebra.Order.BigOperators.Group.Finset
set_option linter.unusedVariables false

namespace EntropyMethodsFormalization

-- [TABLET NODE: RelativeEntropyFiberDecomposition]
theorem RelativeEntropyFiberDecomposition {S T : Type*} [Fintype S] [Fintype T]
    (q p : FiniteProbabilityLaw S) (h : AbsolutelyContinuous q p)
    (f : S → T) :
    ∃ qFiber pFiber : T → FiniteProbabilityLaw S,
    ∃ hFiberAC : ∀ t, 0 < (FinitePushforward q f).mass t →
        AbsolutelyContinuous (qFiber t) (pFiber t),
      (∀ t (ht : 0 < (FinitePushforward q f).mass t) s,
        f s = t →
          (qFiber t).mass s = q.mass s / (FinitePushforward q f).mass t) ∧
      (∀ t (ht : 0 < (FinitePushforward q f).mass t) s,
        f s ≠ t → (qFiber t).mass s = 0) ∧
      (∀ t (ht : 0 < (FinitePushforward q f).mass t) s,
        f s = t →
          (pFiber t).mass s = p.mass s / (FinitePushforward p f).mass t) ∧
      (∀ t (ht : 0 < (FinitePushforward q f).mass t) s,
        f s ≠ t → (pFiber t).mass s = 0) ∧
      FiniteRelativeEntropy q p h -
          FiniteRelativeEntropy (FinitePushforward q f) (FinitePushforward p f)
            (PushforwardAbsolutelyContinuous q p h f)
        =
          (Finset.univ : Finset T).sum fun t =>
            if ht : 0 < (FinitePushforward q f).mass t then
              (FinitePushforward q f).mass t *
                FiniteRelativeEntropy (qFiber t) (pFiber t) (hFiberAC t ht)
            else 0 := by
-- BODY
  classical
  let Q : FiniteProbabilityLaw T := FinitePushforward q f
  let P : FiniteProbabilityLaw T := FinitePushforward p f
  have hQmass (t : T) :
      Q.mass t =
        ((Finset.univ : Finset S).filter (fun s => f s = t)).sum q.mass := by
    simp [Q, FinitePushforward]
  have hPmass (t : T) :
      P.mass t =
        ((Finset.univ : Finset S).filter (fun s => f s = t)).sum p.mass := by
    simp [P, FinitePushforward]
  have hPpos {t : T} (ht : 0 < Q.mass t) : 0 < P.mass t := by
    have hpush : AbsolutelyContinuous Q P := by
      simpa [Q, P] using PushforwardAbsolutelyContinuous q p h f
    have hPne : P.mass t ≠ 0 := by
      intro hzero
      have hQzero := hpush t hzero
      exact (ne_of_gt ht) hQzero
    exact lt_of_le_of_ne (P.nonneg t) (Ne.symm hPne)
  let qFiber : T → FiniteProbabilityLaw S := fun t =>
    if ht : 0 < Q.mass t then
      { mass := fun s => if f s = t then q.mass s / Q.mass t else 0
        nonneg := by
          intro s
          by_cases hs : f s = t
          · simp [hs, div_nonneg (q.nonneg s) (le_of_lt ht)]
          · simp [hs]
        total := by
          have hsum :
              (Finset.univ : Finset S).sum
                    (fun s => if f s = t then q.mass s / Q.mass t else 0)
                =
              ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                    (fun s => q.mass s / Q.mass t) := by
            rw [Finset.sum_filter]
          calc
            (Finset.univ : Finset S).sum
                (fun s => if f s = t then q.mass s / Q.mass t else 0)
                = ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                    (fun s => q.mass s / Q.mass t) := hsum
            _ = (((Finset.univ : Finset S).filter (fun s => f s = t)).sum q.mass) /
                  Q.mass t := by
              simp [div_eq_mul_inv, Finset.sum_mul]
            _ = Q.mass t / Q.mass t := by rw [← hQmass t]
            _ = 1 := div_self (ne_of_gt ht) }
    else q
  let pFiber : T → FiniteProbabilityLaw S := fun t =>
    if ht : 0 < Q.mass t then
      { mass := fun s => if f s = t then p.mass s / P.mass t else 0
        nonneg := by
          intro s
          by_cases hs : f s = t
          · simp [hs, div_nonneg (p.nonneg s) (le_of_lt (hPpos ht))]
          · simp [hs]
        total := by
          have hsum :
              (Finset.univ : Finset S).sum
                    (fun s => if f s = t then p.mass s / P.mass t else 0)
                =
              ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                    (fun s => p.mass s / P.mass t) := by
            rw [Finset.sum_filter]
          calc
            (Finset.univ : Finset S).sum
                (fun s => if f s = t then p.mass s / P.mass t else 0)
                = ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                    (fun s => p.mass s / P.mass t) := hsum
            _ = (((Finset.univ : Finset S).filter (fun s => f s = t)).sum p.mass) /
                  P.mass t := by
              simp [div_eq_mul_inv, Finset.sum_mul]
            _ = P.mass t / P.mass t := by rw [← hPmass t]
            _ = 1 := div_self (ne_of_gt (hPpos ht)) }
    else p
  let hFiberAC : ∀ t, 0 < (FinitePushforward q f).mass t →
      AbsolutelyContinuous (qFiber t) (pFiber t) := by
    intro t ht
    unfold AbsolutelyContinuous
    intro s hps
    have ht' : 0 < Q.mass t := by simpa [Q] using ht
    have hPpos' : 0 < P.mass t := hPpos ht'
    by_cases hs : f s = t
    · have hpzero : p.mass s = 0 := by
        have hden : P.mass t ≠ 0 := ne_of_gt hPpos'
        have hdiv : p.mass s / P.mass t = 0 := by
          simpa [pFiber, ht', hs] using hps
        rcases (div_eq_zero_iff.mp hdiv) with hpzero | hPzero
        · exact hpzero
        · exact False.elim (hden hPzero)
      have hqzero : q.mass s = 0 := h s hpzero
      simp [qFiber, ht', hs, hqzero]
    · simp [qFiber, ht', hs]
  refine ⟨qFiber, pFiber, hFiberAC, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht s hs
    have ht' : 0 < Q.mass t := by simpa [Q] using ht
    simp [qFiber, Q, ht', hs]
  · intro t ht s hs
    have ht' : 0 < Q.mass t := by simpa [Q] using ht
    simp [qFiber, Q, ht', hs]
  · intro t ht s hs
    have ht' : 0 < Q.mass t := by simpa [Q] using ht
    simp [pFiber, Q, P, ht', hs]
  · intro t ht s hs
    have ht' : 0 < Q.mass t := by simpa [Q] using ht
    simp [pFiber, Q, P, ht', hs]
  ·
    have hQzero_mass {t : T} (ht0 : Q.mass t = 0) {s : S} (hs : f s = t) :
        q.mass s = 0 := by
      have hsum : ((Finset.univ : Finset S).filter (fun u => f u = t)).sum q.mass = 0 := by
        simpa [hQmass t] using ht0
      have hnonneg :
          ∀ u ∈ (Finset.univ : Finset S).filter (fun u => f u = t), 0 ≤ q.mass u := by
        intro u _hu
        exact q.nonneg u
      have hmem : s ∈ (Finset.univ : Finset S).filter (fun u => f u = t) := by
        simp [hs]
      exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum s hmem
    have hDq_by_fibers :
        FiniteRelativeEntropy q p h =
          (Finset.univ : Finset T).sum fun t =>
            ((Finset.univ : Finset S).filter (fun s => f s = t)).sum fun s =>
              if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s) := by
      unfold FiniteRelativeEntropy
      simpa using
        (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset S)
          (Finset.univ : Finset T) f
          (fun s => if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s))).symm
    have hDQ_as_positive :
        FiniteRelativeEntropy Q P (by simpa [Q, P] using PushforwardAbsolutelyContinuous q p h f) =
          (Finset.univ : Finset T).sum fun t =>
            if ht : 0 < Q.mass t then Q.mass t * Real.log (Q.mass t / P.mass t) else 0 := by
      unfold FiniteRelativeEntropy
      apply Finset.sum_congr rfl
      intro t _htmem
      by_cases htpos : 0 < Q.mass t
      · have htne : Q.mass t ≠ 0 := ne_of_gt htpos
        simp [htne, htpos]
      · have htzero : Q.mass t = 0 := by
          exact le_antisymm (not_lt.mp htpos) (Q.nonneg t)
        simp [htzero]
    have hFiber_point (t : T) (ht : 0 < Q.mass t) :
        Q.mass t * FiniteRelativeEntropy (qFiber t) (pFiber t)
            (by
              have htQ : 0 < (FinitePushforward q f).mass t := by simpa [Q] using ht
              exact (by
                unfold AbsolutelyContinuous
                intro s hps
                exact hFiberAC t htQ s hps)) =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s => if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)) -
            Q.mass t * Real.log (Q.mass t / P.mass t) := by
      have hQne : Q.mass t ≠ 0 := ne_of_gt ht
      have hPne : P.mass t ≠ 0 := ne_of_gt (hPpos ht)
      let c : ℝ := Real.log (Q.mass t / P.mass t)
      have hterm (s : S) :
          Q.mass t *
              (if (qFiber t).mass s = 0 then 0
               else (qFiber t).mass s *
                  Real.log ((qFiber t).mass s / (pFiber t).mass s))
            =
          if f s = t then
            (if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)) -
              q.mass s * c
          else 0 := by
        by_cases hs : f s = t
        · by_cases hqzero : q.mass s = 0
          · have hqfzero : (qFiber t).mass s = 0 := by
              simp [qFiber, ht, hs, hqzero]
            simp [hs, hqzero, hqfzero, c]
          · have hpne : p.mass s ≠ 0 := by
              intro hpzero
              exact hqzero (h s hpzero)
            have hqfne : q.mass s / Q.mass t ≠ 0 := div_ne_zero hqzero hQne
            have hpfne : p.mass s / P.mass t ≠ 0 := div_ne_zero hpne hPne
            have hratio :
                (q.mass s / Q.mass t) / (p.mass s / P.mass t)
                  = (q.mass s / p.mass s) / (Q.mass t / P.mass t) := by
              field_simp [hQne, hPne, hpne]
            have hlog :
                Real.log ((q.mass s / Q.mass t) / (p.mass s / P.mass t))
                  =
                Real.log (q.mass s / p.mass s) - Real.log (Q.mass t / P.mass t) := by
              rw [hratio]
              rw [Real.log_div (div_ne_zero hqzero hpne) (div_ne_zero hQne hPne)]
            have halg :
                Q.mass t *
                    ((q.mass s / Q.mass t) *
                      Real.log ((q.mass s / Q.mass t) / (p.mass s / P.mass t)))
                  =
                q.mass s * Real.log (q.mass s / p.mass s) - q.mass s * c := by
              rw [hlog]
              field_simp [hQne, c]
              ring
            simp [qFiber, pFiber, ht, hs, hqzero, hqfne, halg, c]
        · simp [qFiber, ht, hs]
      have hsum_univ :
          (Finset.univ : Finset S).sum
              (fun s =>
                Q.mass t *
                  (if (qFiber t).mass s = 0 then 0
                   else (qFiber t).mass s *
                      Real.log ((qFiber t).mass s / (pFiber t).mass s)))
            =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s =>
                (if q.mass s = 0 then 0
                 else q.mass s * Real.log (q.mass s / p.mass s)) -
                  q.mass s * c) := by
        calc
          (Finset.univ : Finset S).sum
              (fun s =>
                Q.mass t *
                  (if (qFiber t).mass s = 0 then 0
                   else (qFiber t).mass s *
                      Real.log ((qFiber t).mass s / (pFiber t).mass s)))
              =
            (Finset.univ : Finset S).sum
              (fun s =>
                if f s = t then
                  (if q.mass s = 0 then 0
                   else q.mass s * Real.log (q.mass s / p.mass s)) -
                    q.mass s * c
                else 0) := by
              apply Finset.sum_congr rfl
              intro s _hs
              exact hterm s
          _ =
            ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s =>
                (if q.mass s = 0 then 0
                 else q.mass s * Real.log (q.mass s / p.mass s)) -
                  q.mass s * c) := by
              rw [Finset.sum_filter]
      have hsplit :
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s =>
                (if q.mass s = 0 then 0
                 else q.mass s * Real.log (q.mass s / p.mass s)) -
                  q.mass s * c)
            =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s => if q.mass s = 0 then 0
               else q.mass s * Real.log (q.mass s / p.mass s)) -
            Q.mass t * c := by
        rw [Finset.sum_sub_distrib]
        have hconst :
            ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                (fun s => q.mass s * c)
              =
            Q.mass t * c := by
          calc
            ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                (fun s => q.mass s * c)
                =
              (((Finset.univ : Finset S).filter (fun s => f s = t)).sum q.mass) * c := by
                rw [Finset.sum_mul]
            _ = Q.mass t * c := by rw [← hQmass t]
        rw [hconst]
      unfold FiniteRelativeEntropy
      rw [Finset.mul_sum]
      calc
        (Finset.univ : Finset S).sum
            (fun x =>
              Q.mass t *
                (if (qFiber t).mass x = 0 then 0
                 else (qFiber t).mass x *
                    Real.log ((qFiber t).mass x / (pFiber t).mass x)))
            =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s =>
                (if q.mass s = 0 then 0
                 else q.mass s * Real.log (q.mass s / p.mass s)) -
                  q.mass s * c) := hsum_univ
        _ =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s => if q.mass s = 0 then 0
               else q.mass s * Real.log (q.mass s / p.mass s)) -
            Q.mass t * c := hsplit
        _ =
          ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
              (fun s => if q.mass s = 0 then 0
               else q.mass s * Real.log (q.mass s / p.mass s)) -
            Q.mass t * Real.log (Q.mass t / P.mass t) := by
            rfl
    calc
      FiniteRelativeEntropy q p h -
          FiniteRelativeEntropy (FinitePushforward q f) (FinitePushforward p f)
            (PushforwardAbsolutelyContinuous q p h f)
          =
        ((Finset.univ : Finset T).sum fun t =>
            ((Finset.univ : Finset S).filter (fun s => f s = t)).sum fun s =>
              if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)) -
          ((Finset.univ : Finset T).sum fun t =>
            if ht : 0 < Q.mass t then Q.mass t * Real.log (Q.mass t / P.mass t) else 0) := by
        rw [hDq_by_fibers]
        have hDQ_goal :
            FiniteRelativeEntropy (FinitePushforward q f) (FinitePushforward p f)
                (PushforwardAbsolutelyContinuous q p h f) =
              (Finset.univ : Finset T).sum fun t =>
                if ht : 0 < Q.mass t then Q.mass t * Real.log (Q.mass t / P.mass t) else 0 := by
          simpa [Q, P] using hDQ_as_positive
        rw [hDQ_goal]
      _ =
        (Finset.univ : Finset T).sum fun t =>
          (((Finset.univ : Finset S).filter (fun s => f s = t)).sum fun s =>
            if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)) -
            (if ht : 0 < Q.mass t then Q.mass t * Real.log (Q.mass t / P.mass t) else 0) := by
        rw [Finset.sum_sub_distrib]
      _ =
          (Finset.univ : Finset T).sum fun t =>
            if ht : 0 < (FinitePushforward q f).mass t then
              (FinitePushforward q f).mass t *
                FiniteRelativeEntropy (qFiber t) (pFiber t) (hFiberAC t ht)
            else 0 := by
        apply Finset.sum_congr rfl
        intro t _htmem
        by_cases ht : 0 < Q.mass t
        · have htQ : 0 < (FinitePushforward q f).mass t := by simpa [Q] using ht
          have hfiber := hFiber_point t ht
          simp [ht, Q] at hfiber ⊢
          exact hfiber.symm
        · have htzero : Q.mass t = 0 := le_antisymm (not_lt.mp ht) (Q.nonneg t)
          have htQnot : ¬ 0 < (FinitePushforward q f).mass t := by
            simpa [Q] using ht
          have hfiber_zero :
              ((Finset.univ : Finset S).filter (fun s => f s = t)).sum
                  (fun s =>
                    if q.mass s = 0 then 0 else q.mass s * Real.log (q.mass s / p.mass s)) = 0 := by
            apply Finset.sum_eq_zero
            intro s hsmem
            have hfs : f s = t := by
              simpa using (Finset.mem_filter.mp hsmem).2
            have hqs : q.mass s = 0 := hQzero_mass htzero hfs
            simp [hqs]
          simp [ht, htQnot, hfiber_zero]

end EntropyMethodsFormalization
