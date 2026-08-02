import EntropyMethodsFormalization.EntropyDefectRelativeEntropy
import EntropyMethodsFormalization.EntropyPairChainRule
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteJointAbsolutelyContinuousProduct
import EntropyMethodsFormalization.FiniteMarginalLeft
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FinitePairIndependence
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.RelativeEntropyNonnegative

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditioningReducesEntropyRight]
theorem ConditioningReducesEntropyRight {S T U : Type*}
    [Fintype S] [Fintype T] [Fintype U]
    (p : FiniteProbabilityLaw (S × (T × U))) :
    FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ≤
      FiniteEntropy (FiniteMarginalLeft p) ∧
    (FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) =
        FiniteEntropy (FiniteMarginalLeft p) ↔
      FinitePairIndependence (FinitePushforward p (fun x => (x.1, x.2.1)))) := by
-- BODY
  classical
  let q : FiniteProbabilityLaw (S × T) :=
    FinitePushforward p (fun x : S × (T × U) => (x.1, x.2.1))
  let qX : FiniteProbabilityLaw S := FiniteMarginalLeft q
  let qY : FiniteProbabilityLaw T := FiniteMarginalRight q
  let pX : FiniteProbabilityLaw S := FiniteMarginalLeft p
  let P : FiniteProbabilityLaw (S × T) := {
    mass := fun st => qX.mass st.1 * qY.mass st.2
    nonneg := fun st => mul_nonneg (qX.nonneg st.1) (qY.nonneg st.2)
    total := by
      calc
        (Finset.univ : Finset (S × T)).sum (fun st => qX.mass st.1 * qY.mass st.2)
            =
          (Finset.univ : Finset S).sum fun s =>
            (Finset.univ : Finset T).sum fun t => qX.mass s * qY.mass t := by
            simpa using
              (Fintype.sum_prod_type'
                (γ := ℝ) (α₁ := S) (α₂ := T)
                (fun s t => qX.mass s * qY.mass t))
        _ = 1 := by
            simp_rw [← Finset.mul_sum]
            simp [qX.total, qY.total]
  }
  have hqX_mass (s : S) : qX.mass s = pX.mass s := by
    simp only [qX, pX, q, FiniteMarginalLeft, FinitePushforward, Finset.sum_filter]
    calc
      _ =
        (∑ x : S × T,
          ∑ y : S × (T × U),
            if x.1 = s then if (y.1, y.2.1) = x then p.mass y else 0 else 0) := by
          apply Finset.sum_congr rfl
          intro x _hx
          by_cases hxs : x.1 = s
          · rw [if_pos hxs]
            apply Finset.sum_congr rfl
            intro y _hy
            simp [hxs]
          · rw [if_neg hxs]
            simp [hxs]
      _ = (∑ y : S × (T × U),
          ∑ x : S × T,
            if x.1 = s then if (y.1, y.2.1) = x then p.mass y else 0 else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ y : S × (T × U), if y.1 = s then p.mass y else 0 := by
          apply Finset.sum_congr rfl
          intro y _hy
          by_cases hs : y.1 = s
          · have hfun :
                (fun x : S × T =>
                  if x.1 = s then if (y.1, y.2.1) = x then p.mass y else 0 else 0) =
                (fun x : S × T => if x = (y.1, y.2.1) then p.mass y else 0) := by
              funext x
              by_cases hx : x = (y.1, y.2.1)
              · subst x
                simp [hs]
              · have hneq : (y.1, y.2.1) ≠ x := by
                  exact fun h => hx h.symm
                simp [hx, hneq]
            rw [hfun]
            simp [hs]
          · have hfun :
                (fun x : S × T =>
                  if x.1 = s then if (y.1, y.2.1) = x then p.mass y else 0 else 0) =
                (fun _x : S × T => 0) := by
              funext x
              by_cases hx : x.1 = s
              · have hneq : (y.1, y.2.1) ≠ x := by
                  intro hyx
                  apply hs
                  calc
                    y.1 = (y.1, y.2.1).1 := rfl
                    _ = x.1 := by rw [hyx]
                    _ = s := hx
                simp [hx, hneq]
              · simp [hx]
            rw [hfun]
            simp [hs]
  have hEntropy_qX : FiniteEntropy qX = FiniteEntropy pX := by
    unfold FiniteEntropy
    apply Finset.sum_congr rfl
    intro s _hs
    rw [hqX_mass s]
  have hzero_left {s : S} (hs : qX.mass s = 0) (t : T) : q.mass (s, t) = 0 := by
    have hsum :
        ((Finset.univ : Finset (S × T)).filter (fun x => x.1 = s)).sum q.mass = 0 := by
      simpa [qX, FiniteMarginalLeft, FinitePushforward] using hs
    have hmem : (s, t) ∈ (Finset.univ : Finset (S × T)).filter (fun x => x.1 = s) := by
      simp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (S × T)).filter (fun x => x.1 = s))
      (f := q.mass)
      (fun x _hx => q.nonneg x)).mp hsum (s, t) hmem
  have hzero_right {t : T} (ht : qY.mass t = 0) (s : S) : q.mass (s, t) = 0 := by
    have hsum :
        ((Finset.univ : Finset (S × T)).filter (fun x => x.2 = t)).sum q.mass = 0 := by
      simpa [qY, FiniteMarginalRight, FinitePushforward] using ht
    have hmem : (s, t) ∈ (Finset.univ : Finset (S × T)).filter (fun x => x.2 = t) := by
      simp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset (S × T)).filter (fun x => x.2 = t))
      (f := q.mass)
      (fun x _hx => q.nonneg x)).mp hsum (s, t) hmem
  let hAC : AbsolutelyContinuous q P := by
    intro st hPzero
    have hprod : qX.mass st.1 * qY.mass st.2 = 0 := by
      simpa [P] using hPzero
    rcases mul_eq_zero.mp hprod with hx | hy
    · exact hzero_left hx st.2
    · exact hzero_right hy st.1
  have hdef :
      FiniteEntropy qX + FiniteEntropy qY - FiniteEntropy q =
        FiniteRelativeEntropy q P hAC := by
    have hP_ne_of_q_ne {st : S × T} (hst : q.mass st ≠ 0) :
        P.mass st ≠ 0 := by
      intro hPzero
      exact hst (hAC st hPzero)
    have hP_pos_of_q_ne {st : S × T} (hst : q.mass st ≠ 0) :
        0 < P.mass st :=
      lt_of_le_of_ne (P.nonneg st) (Ne.symm (hP_ne_of_q_ne (st := st) hst))
    have hrel_point (st : S × T) :
        (if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st / P.mass st)) =
          (if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st)) -
            q.mass st * Real.log (qX.mass st.1) -
            q.mass st * Real.log (qY.mass st.2) := by
      by_cases hst : q.mass st = 0
      · simp [hst]
      · have hqpos : 0 < q.mass st := lt_of_le_of_ne (q.nonneg st) (Ne.symm hst)
        have hPpos : 0 < P.mass st := hP_pos_of_q_ne (st := st) hst
        have hxne : qX.mass st.1 ≠ 0 := by
          intro hx
          exact hst (hzero_left hx st.2)
        have hyne : qY.mass st.2 ≠ 0 := by
          intro hy
          exact hst (hzero_right hy st.1)
        have hlogP : Real.log (P.mass st) =
            Real.log (qX.mass st.1) + Real.log (qY.mass st.2) := by
          simpa [P] using Real.log_mul hxne hyne
        have hlog :
            Real.log (q.mass st / P.mass st) =
              Real.log (q.mass st) -
                (Real.log (qX.mass st.1) + Real.log (qY.mass st.2)) := by
          rw [Real.log_div hqpos.ne' hPpos.ne', hlogP]
        rw [if_neg hst, if_neg hst, hlog]
        ring
    have hrel_expand :
        FiniteRelativeEntropy q P hAC =
          (Finset.univ : Finset (S × T)).sum
              (fun st => if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st)) -
            (Finset.univ : Finset (S × T)).sum
              (fun st => q.mass st * Real.log (qX.mass st.1)) -
            (Finset.univ : Finset (S × T)).sum
              (fun st => q.mass st * Real.log (qY.mass st.2)) := by
      unfold FiniteRelativeEntropy
      calc
        (Finset.univ : Finset (S × T)).sum
            (fun st => if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st / P.mass st)) =
          (Finset.univ : Finset (S × T)).sum
            (fun st =>
              (if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st)) -
                q.mass st * Real.log (qX.mass st.1) -
                q.mass st * Real.log (qY.mass st.2)) := by
            apply Finset.sum_congr rfl
            intro st _hst
            exact hrel_point st
        _ =
          (Finset.univ : Finset (S × T)).sum
              (fun st => if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st)) -
            (Finset.univ : Finset (S × T)).sum
              (fun st => q.mass st * Real.log (qX.mass st.1)) -
            (Finset.univ : Finset (S × T)).sum
              (fun st => q.mass st * Real.log (qY.mass st.2)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    have hleft_cross :
        (Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (qX.mass st.1)) =
          (Finset.univ : Finset S).sum (fun s => qX.mass s * Real.log (qX.mass s)) := by
      calc
        (Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (qX.mass st.1)) =
          (Finset.univ : Finset S).sum fun s =>
            (Finset.univ : Finset T).sum fun t =>
              q.mass (s, t) * Real.log (qX.mass s) := by
            simpa using
              (Fintype.sum_prod_type'
                (γ := ℝ) (α₁ := S) (α₂ := T)
                (fun s t => q.mass (s, t) * Real.log (qX.mass s)))
        _ =
          (Finset.univ : Finset S).sum fun s =>
            ((Finset.univ : Finset T).sum fun t => q.mass (s, t)) *
              Real.log (qX.mass s) := by
            apply Finset.sum_congr rfl
            intro s _hs
            rw [Finset.sum_mul]
        _ = (Finset.univ : Finset S).sum (fun s => qX.mass s * Real.log (qX.mass s)) := by
            apply Finset.sum_congr rfl
            intro s _hs
            congr 1
            dsimp [qX, FiniteMarginalLeft, FinitePushforward]
            symm
            refine Finset.sum_bij (fun x _ => x.2)
              (by intro x hx; simp)
              (by
                intro x hx y hy hxy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                ext
                · exact hx.trans hy.symm
                · exact hxy)
              (by
                intro t ht
                exact ⟨(s, t), by simp, rfl⟩)
              (by
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                rcases x with ⟨s', t'⟩
                simp only at hx
                subst s'
                rfl)
    have hright_cross :
        (Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (qY.mass st.2)) =
          (Finset.univ : Finset T).sum (fun t => qY.mass t * Real.log (qY.mass t)) := by
      calc
        (Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (qY.mass st.2)) =
          (Finset.univ : Finset S).sum fun s =>
            (Finset.univ : Finset T).sum fun t =>
              q.mass (s, t) * Real.log (qY.mass t) := by
            simpa using
              (Fintype.sum_prod_type'
                (γ := ℝ) (α₁ := S) (α₂ := T)
                (fun s t => q.mass (s, t) * Real.log (qY.mass t)))
        _ =
          (Finset.univ : Finset T).sum fun t =>
            (Finset.univ : Finset S).sum fun s =>
              q.mass (s, t) * Real.log (qY.mass t) := by
            rw [Finset.sum_comm]
        _ =
          (Finset.univ : Finset T).sum fun t =>
            ((Finset.univ : Finset S).sum fun s => q.mass (s, t)) *
              Real.log (qY.mass t) := by
            apply Finset.sum_congr rfl
            intro t _ht
            rw [Finset.sum_mul]
        _ = (Finset.univ : Finset T).sum (fun t => qY.mass t * Real.log (qY.mass t)) := by
            apply Finset.sum_congr rfl
            intro t _ht
            congr 1
            dsimp [qY, FiniteMarginalRight, FinitePushforward]
            symm
            refine Finset.sum_bij (fun x _ => x.1)
              (by intro x hx; simp)
              (by
                intro x hx y hy hxy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                ext
                · exact hxy
                · exact hx.trans hy.symm)
              (by
                intro s hs
                exact ⟨(s, t), by simp, rfl⟩)
              (by
                intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                rcases x with ⟨s', t'⟩
                simp only at hx
                subst t'
                rfl)
    have hjoint_no_if :
        (Finset.univ : Finset (S × T)).sum
            (fun st => if q.mass st = 0 then 0 else q.mass st * Real.log (q.mass st)) =
          (Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (q.mass st)) := by
      apply Finset.sum_congr rfl
      intro st _hst
      by_cases hst : q.mass st = 0
      · simp [hst]
      · simp [hst]
    have hq_entropy_sum :
        FiniteEntropy q =
          -((Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (q.mass st))) := by
      unfold FiniteEntropy
      calc
        (Finset.univ : Finset (S × T)).sum
            (fun st => if q.mass st = 0 then 0 else -q.mass st * Real.log (q.mass st)) =
          (Finset.univ : Finset (S × T)).sum
            (fun st => -(q.mass st * Real.log (q.mass st))) := by
            apply Finset.sum_congr rfl
            intro st _hst
            by_cases hst : q.mass st = 0
            · simp [hst]
            · simp [hst]
        _ = -((Finset.univ : Finset (S × T)).sum
            (fun st => q.mass st * Real.log (q.mass st))) := by
            rw [Finset.sum_neg_distrib]
    have hqx_entropy_sum :
        FiniteEntropy qX =
          -((Finset.univ : Finset S).sum
            (fun s => qX.mass s * Real.log (qX.mass s))) := by
      unfold FiniteEntropy
      calc
        (Finset.univ : Finset S).sum
            (fun s => if qX.mass s = 0 then 0 else -qX.mass s * Real.log (qX.mass s)) =
          (Finset.univ : Finset S).sum
            (fun s => -(qX.mass s * Real.log (qX.mass s))) := by
            apply Finset.sum_congr rfl
            intro s _hs
            by_cases hs : qX.mass s = 0
            · simp [hs]
            · simp [hs]
        _ = -((Finset.univ : Finset S).sum
            (fun s => qX.mass s * Real.log (qX.mass s))) := by
            rw [Finset.sum_neg_distrib]
    have hqy_entropy_sum :
        FiniteEntropy qY =
          -((Finset.univ : Finset T).sum
            (fun t => qY.mass t * Real.log (qY.mass t))) := by
      unfold FiniteEntropy
      calc
        (Finset.univ : Finset T).sum
            (fun t => if qY.mass t = 0 then 0 else -qY.mass t * Real.log (qY.mass t)) =
          (Finset.univ : Finset T).sum
            (fun t => -(qY.mass t * Real.log (qY.mass t))) := by
            apply Finset.sum_congr rfl
            intro t _ht
            by_cases ht : qY.mass t = 0
            · simp [ht]
            · simp [ht]
        _ = -((Finset.univ : Finset T).sum
            (fun t => qY.mass t * Real.log (qY.mass t))) := by
            rw [Finset.sum_neg_distrib]
    rw [hrel_expand, hleft_cross, hright_cross, hjoint_no_if]
    rw [hqx_entropy_sum, hqy_entropy_sum, hq_entropy_sum]
    ring
  have hchain : FiniteEntropy q = FiniteEntropy qY + FiniteConditionalEntropy q := by
    simpa [qY] using EntropyPairChainRule q
  have hdef_cond :
      FiniteEntropy qX - FiniteConditionalEntropy q =
        FiniteRelativeEntropy q P hAC := by
    linarith
  have hrel := RelativeEntropyNonnegative q P hAC
  constructor
  · have hnonneg : 0 ≤ FiniteEntropy qX - FiniteConditionalEntropy q := by
      rw [hdef_cond]
      exact hrel.1
    rw [← hEntropy_qX]
    linarith
  · constructor
    · intro heq
      have hD0 : FiniteRelativeEntropy q P hAC = 0 := by
        rw [← hdef_cond]
        rw [heq, hEntropy_qX]
        ring
      have hpoint : ∀ st : S × T, q.mass st = P.mass st := hrel.2.mp hD0
      intro s t
      exact hpoint (s, t)
    · intro hind
      have hpoint : ∀ st : S × T, q.mass st = P.mass st := by
        intro st
        simpa [P] using hind st.1 st.2
      have hD0 : FiniteRelativeEntropy q P hAC = 0 := hrel.2.mpr hpoint
      have hzero : FiniteEntropy qX - FiniteConditionalEntropy q = 0 := by
        rw [hdef_cond, hD0]
      rw [← hEntropy_qX]
      linarith

end EntropyMethodsFormalization
