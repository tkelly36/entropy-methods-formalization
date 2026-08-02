import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyPairChainRule]
theorem EntropyPairChainRule {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) :
    FiniteEntropy p = FiniteEntropy (FiniteMarginalRight p) +
      FiniteConditionalEntropy p := by
-- BODY
  classical
  let m : T → ℝ := (FiniteMarginalRight p).mass
  have hmarg : ∀ t : T, m t = (Finset.univ : Finset S).sum (fun s => p.mass (s, t)) := by
    intro t
    dsimp [m, FiniteMarginalRight, FinitePushforward]
    refine Finset.sum_bij (fun x _ => x.1) (by intro x hx; simp) ?inj ?surj ?eq
    · intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      ext
      · exact hxy
      · exact hx.trans hy.symm
    · intro s hs
      exact ⟨(s, t), by simp, rfl⟩
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      calc
        p.mass x = p.mass (x.1, x.2) := by rw [Prod.eta]
        _ = p.mass (x.1, t) := by rw [hx]
  have hzeroFiber : ∀ {t : T}, m t = 0 → ∀ s : S, p.mass (s, t) = 0 := by
    intro t ht s
    have hsum : (Finset.univ : Finset S).sum (fun s => p.mass (s, t)) = 0 := by
      simpa [hmarg t] using ht
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset S)) (f := fun s => p.mass (s, t))
      (by intro s hs; exact p.nonneg (s, t))).1 hsum
    exact hall s (by simp)
  have hposMargOfPosJoint :
      ∀ {s : S} {t : T}, 0 < p.mass (s, t) → 0 < m t := by
    intro s t hpst
    have hnonneg : 0 ≤ m t := by
      dsimp [m]
      exact (FiniteMarginalRight p).nonneg t
    refine lt_of_le_of_ne hnonneg ?_
    intro hmt
    have hpzero := hzeroFiber (t := t) hmt.symm s
    linarith
  have hcond_eq :
      ∀ {s : S} {t : T}, m t ≠ 0 →
        FiniteConditionalMass p t s = p.mass (s, t) / m t := by
    intro s t hmt
    simp [FiniteConditionalMass, m, hmt]
  have hjoint_eq_m_mul_cond :
      ∀ {s : S} {t : T}, m t ≠ 0 →
        p.mass (s, t) = m t * FiniteConditionalMass p t s := by
    intro s t hmt
    rw [hcond_eq (s := s) (t := t) hmt]
    exact (mul_div_cancel₀ (p.mass (s, t)) hmt).symm
  have hcond_zero_of_joint_zero :
      ∀ {s : S} {t : T}, p.mass (s, t) = 0 → FiniteConditionalMass p t s = 0 := by
    intro s t hpst
    by_cases hmt : m t = 0
    · simp [FiniteConditionalMass, m, hmt]
    · rw [hcond_eq (s := s) (t := t) hmt, hpst]
      simp
  have hsummand_split :
      ∀ {s : S} {t : T}, m t ≠ 0 →
        (if p.mass (s, t) = 0 then 0 else
          -p.mass (s, t) * Real.log (p.mass (s, t))) =
        -p.mass (s, t) * Real.log (m t) +
          m t *
            (-(if FiniteConditionalMass p t s = 0 then 0 else
              FiniteConditionalMass p t s *
                Real.log (FiniteConditionalMass p t s))) := by
    intro s t hmt
    by_cases hpst : p.mass (s, t) = 0
    · have hc : FiniteConditionalMass p t s = 0 :=
        hcond_zero_of_joint_zero (s := s) (t := t) hpst
      simp [hpst, hc]
    · have hprod := hjoint_eq_m_mul_cond (s := s) (t := t) hmt
      have hcne : FiniteConditionalMass p t s ≠ 0 := by
        intro hc
        apply hpst
        rw [hprod, hc, mul_zero]
      have hlog :
          Real.log (p.mass (s, t)) =
            Real.log (m t) + Real.log (FiniteConditionalMass p t s) := by
        calc
          Real.log (p.mass (s, t)) =
              Real.log (m t * FiniteConditionalMass p t s) := by rw [hprod]
          _ = Real.log (m t) + Real.log (FiniteConditionalMass p t s) := by
              rw [Real.log_mul hmt hcne]
      rw [if_neg hpst, if_neg hcne, hlog]
      calc
        -p.mass (s, t) *
              (Real.log (m t) + Real.log (FiniteConditionalMass p t s)) =
            -p.mass (s, t) * Real.log (m t) +
              p.mass (s, t) * (-Real.log (FiniteConditionalMass p t s)) := by
          ring
        _ = -p.mass (s, t) * Real.log (m t) +
              m t * (-(FiniteConditionalMass p t s *
                Real.log (FiniteConditionalMass p t s))) := by
          rw [hprod]
          ring
  have hfiber_split :
      ∀ t : T,
        (Finset.univ : Finset S).sum (fun s =>
          if p.mass (s, t) = 0 then 0 else
            -p.mass (s, t) * Real.log (p.mass (s, t))) =
        (if m t = 0 then 0 else -m t * Real.log (m t)) +
          m t *
            (-(Finset.univ : Finset S).sum fun s =>
              let c := FiniteConditionalMass p t s
              if c = 0 then 0 else c * Real.log c) := by
    intro t
    by_cases hmt : m t = 0
    · have hpzero : ∀ s : S, p.mass (s, t) = 0 := hzeroFiber hmt
      have hczero : ∀ s : S, FiniteConditionalMass p t s = 0 := by
        intro s
        simp [FiniteConditionalMass, m, hmt]
      simp [hmt, hpzero, hczero]
    · rw [if_neg hmt]
      calc
        (Finset.univ : Finset S).sum (fun s =>
            if p.mass (s, t) = 0 then 0 else
              -p.mass (s, t) * Real.log (p.mass (s, t))) =
            (Finset.univ : Finset S).sum (fun s =>
              -p.mass (s, t) * Real.log (m t) +
                m t *
                  (-(if FiniteConditionalMass p t s = 0 then 0 else
                    FiniteConditionalMass p t s *
                      Real.log (FiniteConditionalMass p t s)))) := by
          refine Finset.sum_congr rfl ?_
          intro s hs
          exact hsummand_split (s := s) (t := t) hmt
        _ =
            ((Finset.univ : Finset S).sum (fun s =>
              -p.mass (s, t) * Real.log (m t))) +
            ((Finset.univ : Finset S).sum (fun s =>
              m t *
                (-(if FiniteConditionalMass p t s = 0 then 0 else
                  FiniteConditionalMass p t s *
                    Real.log (FiniteConditionalMass p t s))))) := by
          rw [Finset.sum_add_distrib]
        _ =
            -m t * Real.log (m t) +
              m t *
                ((Finset.univ : Finset S).sum (fun s =>
                  (-(if FiniteConditionalMass p t s = 0 then 0 else
                    FiniteConditionalMass p t s *
                      Real.log (FiniteConditionalMass p t s))))) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          rw [Finset.sum_neg_distrib]
          rw [← hmarg t]
        _ =
            -m t * Real.log (m t) +
              m t *
                (-(Finset.univ : Finset S).sum fun s =>
                  let c := FiniteConditionalMass p t s
                  if c = 0 then 0 else c * Real.log c) := by
          rw [Finset.sum_neg_distrib]
  have hjoint_entropy :
      FiniteEntropy p =
        (Finset.univ : Finset T).sum (fun t =>
          (Finset.univ : Finset S).sum (fun s =>
            if p.mass (s, t) = 0 then 0 else
              -p.mass (s, t) * Real.log (p.mass (s, t)))) := by
    unfold FiniteEntropy
    calc
      (Finset.univ : Finset (S × T)).sum (fun x =>
          if p.mass x = 0 then 0 else -p.mass x * Real.log (p.mass x)) =
          (Finset.univ : Finset (S × T)).sum (fun x =>
            if p.mass (x.1, x.2) = 0 then 0 else
              -p.mass (x.1, x.2) * Real.log (p.mass (x.1, x.2))) := by
        refine Finset.sum_congr rfl ?_
        intro x hx
        rw [Prod.eta x]
      _ =
          (Finset.univ : Finset S).sum (fun s =>
            (Finset.univ : Finset T).sum (fun t =>
              if p.mass (s, t) = 0 then 0 else
                -p.mass (s, t) * Real.log (p.mass (s, t)))) := by
        simpa using
          (Fintype.sum_prod_type'
            (γ := ℝ) (α₁ := S) (α₂ := T)
            (fun s t =>
              if p.mass (s, t) = 0 then 0 else
                -p.mass (s, t) * Real.log (p.mass (s, t))))
      _ =
          (Finset.univ : Finset T).sum (fun t =>
            (Finset.univ : Finset S).sum (fun s =>
              if p.mass (s, t) = 0 then 0 else
                -p.mass (s, t) * Real.log (p.mass (s, t)))) := by
        rw [Finset.sum_comm]
  rw [hjoint_entropy]
  unfold FiniteEntropy FiniteConditionalEntropy
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro t ht
  exact hfiber_split t

end EntropyMethodsFormalization
