import EntropyMethodsFormalization.ConditioningReducesEntropyRight
import EntropyMethodsFormalization.EntropyDefectRelativeEntropy
import EntropyMethodsFormalization.EntropyPairChainRule
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalIndependence
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteJointAbsolutelyContinuousProduct
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.RelativeEntropyNonnegative

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditioningReducesEntropyLeft]
theorem ConditioningReducesEntropyLeft {S T U : Type*}
    [Fintype S] [Fintype T] [Fintype U]
    (p : FiniteProbabilityLaw (S × (T × U))) :
    FiniteConditionalEntropy p ≤
      FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ∧
    (FiniteConditionalEntropy p =
        FiniteConditionalEntropy (FinitePushforward p (fun x => (x.1, x.2.1))) ↔
      FiniteConditionalIndependence p) := by
-- BODY
  classical
  let q : FiniteProbabilityLaw (S × T) :=
    FinitePushforward p (fun x : S × (T × U) => (x.1, x.2.1))
  let py : FiniteProbabilityLaw ((S × U) × T) :=
    FinitePushforward p (fun x : S × (T × U) => ((x.1, x.2.2), x.2.1))
  let pYZ : FiniteProbabilityLaw (U × T) :=
    FinitePushforward p (fun x : S × (T × U) => (x.2.2, x.2.1))
  let a : T → ℝ := fun y => (FiniteMarginalRight py).mass y
  have hpy_mass (s : S) (y : T) (u : U) :
      py.mass ((s, u), y) = p.mass (s, (y, u)) := by
    unfold py FinitePushforward
    simp only
    refine Finset.sum_eq_single (s, (y, u)) ?_ ?_
    · intro z hz hzne
      have hz_eq : z = (s, (y, u)) := by
        rcases z with ⟨s', y', u'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        injection hz with hsu hy
        injection hsu with hs hu
        subst s'
        subst u'
        subst y'
        rfl
      exact (hzne hz_eq).elim
    · intro hnot
      simp at hnot
  have hpYZ_mass (y : T) (u : U) :
      pYZ.mass (u, y) = (Finset.univ : Finset S).sum (fun s => p.mass (s, (y, u))) := by
    unfold pYZ FinitePushforward
    simp only
    refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
    · intro z hz
      simp
    · intro z₁ hz₁ z₂ hz₂ h
      rcases z₁ with ⟨s₁, y₁, u₁⟩
      rcases z₂ with ⟨s₂, y₂, u₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      injection hz₁ with hu₁ hy₁
      injection hz₂ with hu₂ hy₂
      subst u₁
      subst u₂
      subst y₁
      subst y₂
      simpa using h
    · intro s hs
      exact ⟨(s, (y, u)), by simp, rfl⟩
    · intro z hz
      rcases z with ⟨s, y', u'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      injection hz with hu hy
      subst u'
      subst y'
      rfl
  have hq_mass (s : S) (y : T) :
      q.mass (s, y) = (Finset.univ : Finset U).sum (fun u => p.mass (s, (y, u))) := by
    unfold q FinitePushforward
    simp only
    refine Finset.sum_bij (fun z _ => z.2.2) ?_ ?_ ?_ ?_
    · intro z hz
      simp
    · intro z₁ hz₁ z₂ hz₂ h
      rcases z₁ with ⟨s₁, y₁, u₁⟩
      rcases z₂ with ⟨s₂, y₂, u₂⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
      injection hz₁ with hs₁ hy₁
      injection hz₂ with hs₂ hy₂
      subst s₁
      subst s₂
      subst y₁
      subst y₂
      simpa using h
    · intro u hu
      exact ⟨(s, (y, u)), by simp, rfl⟩
    · intro z hz
      rcases z with ⟨s', y', u⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      injection hz with hs hy
      subst s'
      subst y'
      rfl
  have ha_eq_sum (y : T) :
      a y = (Finset.univ : Finset (S × U)).sum fun xu => py.mass (xu, y) := by
    unfold a FiniteMarginalRight FinitePushforward
    simp only
    symm
    refine Finset.sum_bij (fun xu _ => (xu, y)) ?_ ?_ ?_ ?_
    · intro xu hxu
      simp
    · intro x₁ hx₁ x₂ hx₂ h
      simpa using congrArg Prod.fst h
    · intro z hz
      refine ⟨z.1, by simp, ?_⟩
      cases z with
      | mk xu y' =>
          simp at hz ⊢
          exact hz.symm
    · intro xu hxu
      rfl
  let fiberLaw (y : T) (hy : a y ≠ 0) : FiniteProbabilityLaw (S × U) :=
    { mass := fun xu => FiniteConditionalMass py y xu
      nonneg := by
        intro xu
        have hay_nonneg : 0 ≤ a y := (FiniteMarginalRight py).nonneg y
        unfold FiniteConditionalMass a at *
        rw [if_neg hy]
        exact div_nonneg (py.nonneg (xu, y)) hay_nonneg
      total := by
        unfold FiniteConditionalMass
        have hy' : (FiniteMarginalRight py).mass y ≠ 0 := by
          simpa [a] using hy
        simp only [if_neg hy']
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← ha_eq_sum y]
        exact mul_inv_cancel₀ hy }
  have hzero_fiber (y : T) (hy : a y = 0) (xu : S × U) :
      FiniteConditionalMass py y xu = 0 := by
    unfold FiniteConditionalMass
    have hy' : (FiniteMarginalRight py).mass y = 0 := by
      simpa [a] using hy
    simp [hy']
  have hfiber_mass (y : T) (hy : a y ≠ 0) (s : S) (u : U) :
      (fiberLaw y hy).mass (s, u) = p.mass (s, (y, u)) / a y := by
    change FiniteConditionalMass py y (s, u) = p.mass (s, (y, u)) / a y
    unfold FiniteConditionalMass
    have hy' : (FiniteMarginalRight py).mass y ≠ 0 := by
      simpa [a] using hy
    rw [if_neg hy']
    rw [hpy_mass]
  have hq_right_mass (y : T) :
      (FiniteMarginalRight q).mass y = a y := by
    calc
      (FiniteMarginalRight q).mass y =
          (Finset.univ : Finset S).sum fun s => q.mass (s, y) := by
        unfold FiniteMarginalRight FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨s₁, y₁⟩
          rcases z₂ with ⟨s₂, y₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          subst y₁
          subst y₂
          simpa using h
        · intro s hs
          exact ⟨(s, y), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨s, y'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          subst y'
          rfl
      _ = (Finset.univ : Finset S).sum
            (fun s => (Finset.univ : Finset U).sum fun u => p.mass (s, (y, u))) := by
        exact Finset.sum_congr rfl (by intro s hs; exact hq_mass s y)
      _ = (Finset.univ : Finset (S × U)).sum fun xu => p.mass (xu.1, (y, xu.2)) := by
        simpa using
          (Fintype.sum_prod_type'
            (γ := ℝ) (α₁ := S) (α₂ := U)
            (fun s u => p.mass (s, (y, u)))).symm
      _ = a y := by
        rw [ha_eq_sum y]
        apply Finset.sum_congr rfl
        intro xu hxu
        rcases xu with ⟨s, u⟩
        rw [hpy_mass]
  have hpYZ_right_mass (y : T) :
      (FiniteMarginalRight pYZ).mass y = a y := by
    calc
      (FiniteMarginalRight pYZ).mass y =
          (Finset.univ : Finset U).sum fun u => pYZ.mass (u, y) := by
        unfold FiniteMarginalRight FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨u₁, y₁⟩
          rcases z₂ with ⟨u₂, y₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          subst y₁
          subst y₂
          simpa using h
        · intro u hu
          exact ⟨(u, y), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨u, y'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          subst y'
          rfl
      _ = (Finset.univ : Finset U).sum
            (fun u => (Finset.univ : Finset S).sum fun s => p.mass (s, (y, u))) := by
        exact Finset.sum_congr rfl (by intro u hu; exact hpYZ_mass y u)
      _ = (Finset.univ : Finset (S × U)).sum fun xu => p.mass (xu.1, (y, xu.2)) := by
        rw [Finset.sum_comm]
        simpa using
          (Fintype.sum_prod_type'
            (γ := ℝ) (α₁ := S) (α₂ := U)
            (fun s u => p.mass (s, (y, u)))).symm
      _ = a y := by
        rw [ha_eq_sum y]
        apply Finset.sum_congr rfl
        intro xu hxu
        rcases xu with ⟨s, u⟩
        rw [hpy_mass]
  have hp_right_mass_pair (y : T) (u : U) :
      (FiniteMarginalRight p).mass (y, u) = pYZ.mass (u, y) := by
    calc
      (FiniteMarginalRight p).mass (y, u) =
          (Finset.univ : Finset S).sum fun s => p.mass (s, (y, u)) := by
        unfold FiniteMarginalRight FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨s₁, y₁, u₁⟩
          rcases z₂ with ⟨s₂, y₂, u₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          injection hz₁ with hy₁ hu₁
          injection hz₂ with hy₂ hu₂
          subst y₁
          subst y₂
          subst u₁
          subst u₂
          simpa using h
        · intro s hs
          exact ⟨(s, (y, u)), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨s, y', u'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          injection hz with hy hu
          subst y'
          subst u'
          rfl
      _ = pYZ.mass (u, y) := by
        rw [hpYZ_mass y u]
  have hfiber_x_marginal (y : T) (hy : a y ≠ 0) (s : S) :
      (Finset.univ : Finset U).sum (fun u => (fiberLaw y hy).mass (s, u)) =
        FiniteConditionalMass q y s := by
    rw [FiniteConditionalMass]
    have hyq : (FiniteMarginalRight q).mass y ≠ 0 := by
      simpa [hq_right_mass y] using hy
    rw [if_neg hyq]
    rw [hq_right_mass y, hq_mass s y]
    calc
      (Finset.univ : Finset U).sum (fun u => (fiberLaw y hy).mass (s, u)) =
          (Finset.univ : Finset U).sum (fun u => p.mass (s, (y, u)) / a y) := by
        exact Finset.sum_congr rfl (by intro u hu; exact hfiber_mass y hy s u)
      _ = ((Finset.univ : Finset U).sum fun u => p.mass (s, (y, u))) / a y := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
  have hfiber_z_marginal (y : T) (hy : a y ≠ 0) (u : U) :
      (Finset.univ : Finset S).sum (fun s => (fiberLaw y hy).mass (s, u)) =
        FiniteConditionalMass pYZ y u := by
    rw [FiniteConditionalMass]
    have hyz : (FiniteMarginalRight pYZ).mass y ≠ 0 := by
      simpa [hpYZ_right_mass y] using hy
    rw [if_neg hyz]
    rw [hpYZ_right_mass y, hpYZ_mass y u]
    calc
      (Finset.univ : Finset S).sum (fun s => (fiberLaw y hy).mass (s, u)) =
          (Finset.univ : Finset S).sum (fun s => p.mass (s, (y, u)) / a y) := by
        exact Finset.sum_congr rfl (by intro s hs; exact hfiber_mass y hy s u)
      _ = ((Finset.univ : Finset S).sum fun s => p.mass (s, (y, u))) / a y := by
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
  have hfiber_right_mass (y : T) (hy : a y ≠ 0) (u : U) :
      (FiniteMarginalRight (fiberLaw y hy)).mass u =
        FiniteConditionalMass pYZ y u := by
    calc
      (FiniteMarginalRight (fiberLaw y hy)).mass u =
          (Finset.univ : Finset S).sum fun s => (fiberLaw y hy).mass (s, u) := by
        unfold FiniteMarginalRight FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨s₁, u₁⟩
          rcases z₂ with ⟨s₂, u₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          subst u₁
          subst u₂
          simpa using h
        · intro s hs
          exact ⟨(s, u), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨s, u'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          subst u'
          rfl
      _ = FiniteConditionalMass pYZ y u := hfiber_z_marginal y hy u
  have hEntropy_fiber_right (y : T) (hy : a y ≠ 0) :
      FiniteEntropy (FiniteMarginalRight (fiberLaw y hy)) =
        -((Finset.univ : Finset U).sum fun u =>
          let c := FiniteConditionalMass pYZ y u
          if c = 0 then 0 else c * Real.log c) := by
    unfold FiniteEntropy
    calc
      (Finset.univ : Finset U).sum
          (fun u =>
            if (FiniteMarginalRight (fiberLaw y hy)).mass u = 0 then 0
            else
              -(FiniteMarginalRight (fiberLaw y hy)).mass u *
                Real.log ((FiniteMarginalRight (fiberLaw y hy)).mass u)) =
        (Finset.univ : Finset U).sum
          (fun u =>
            if FiniteConditionalMass pYZ y u = 0 then 0
            else
              -(FiniteConditionalMass pYZ y u) *
                Real.log (FiniteConditionalMass pYZ y u)) := by
          apply Finset.sum_congr rfl
          intro u _hu
          rw [hfiber_right_mass y hy u]
      _ =
        (Finset.univ : Finset U).sum
          (fun u =>
            -(if FiniteConditionalMass pYZ y u = 0 then 0
              else FiniteConditionalMass pYZ y u *
                Real.log (FiniteConditionalMass pYZ y u))) := by
          apply Finset.sum_congr rfl
          intro u _hu
          by_cases hu0 : FiniteConditionalMass pYZ y u = 0
          · simp [hu0]
          · simp [hu0]
      _ =
        -((Finset.univ : Finset U).sum fun u =>
          let c := FiniteConditionalMass pYZ y u
          if c = 0 then 0 else c * Real.log c) := by
          rw [Finset.sum_neg_distrib]
  have hfiber_left_mass (y : T) (hy : a y ≠ 0) (s : S) :
      (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)).mass s =
        FiniteConditionalMass q y s := by
    calc
      (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)).mass s =
          (Finset.univ : Finset U).sum fun u => (fiberLaw y hy).mass (s, u) := by
        unfold FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => z.2) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨s₁, u₁⟩
          rcases z₂ with ⟨s₂, u₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          subst s₁
          subst s₂
          simpa using h
        · intro u hu
          exact ⟨(s, u), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨s', u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          subst s'
          rfl
      _ = FiniteConditionalMass q y s := hfiber_x_marginal y hy s
  have hfiber_cond_mass (y : T) (hy : a y ≠ 0) (u : U) (s : S) :
      FiniteConditionalMass (fiberLaw y hy) u s =
        FiniteConditionalMass p (y, u) s := by
    unfold FiniteConditionalMass
    rw [hfiber_right_mass y hy u]
    rw [hp_right_mass_pair y u]
    have hpYZ_cond :
        FiniteConditionalMass pYZ y u = pYZ.mass (u, y) / a y := by
      unfold FiniteConditionalMass
      have hyz : (FiniteMarginalRight pYZ).mass y ≠ 0 := by
        simpa [hpYZ_right_mass y] using hy
      rw [if_neg hyz, hpYZ_right_mass y]
    rw [hpYZ_cond]
    by_cases hu0 : pYZ.mass (u, y) = 0
    · rw [if_pos]
      · rw [if_pos]
        simp [hu0]
      · simp [hu0]
    · rw [if_neg]
      · rw [if_neg hu0]
        rw [hfiber_mass y hy s u]
        field_simp [hy, hu0]
      · exact div_ne_zero hu0 hy
  have hEntropy_fiber_left (y : T) (hy : a y ≠ 0) :
      FiniteEntropy (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)) =
        -((Finset.univ : Finset S).sum fun s =>
          let c := FiniteConditionalMass q y s
          if c = 0 then 0 else c * Real.log c) := by
    unfold FiniteEntropy
    calc
      (Finset.univ : Finset S).sum
          (fun s =>
            if (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)).mass s = 0
            then 0
            else
              -(FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)).mass s *
                Real.log
                  ((FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)).mass s)) =
        (Finset.univ : Finset S).sum
          (fun s =>
            if FiniteConditionalMass q y s = 0 then 0
            else
              -(FiniteConditionalMass q y s) *
                Real.log (FiniteConditionalMass q y s)) := by
          apply Finset.sum_congr rfl
          intro s _hs
          rw [hfiber_left_mass y hy s]
      _ =
        (Finset.univ : Finset S).sum
          (fun s =>
            -(if FiniteConditionalMass q y s = 0 then 0
              else FiniteConditionalMass q y s *
                Real.log (FiniteConditionalMass q y s))) := by
          apply Finset.sum_congr rfl
          intro s _hs
          by_cases hs0 : FiniteConditionalMass q y s = 0
          · simp [hs0]
          · simp [hs0]
      _ =
        -((Finset.univ : Finset S).sum fun s =>
          let c := FiniteConditionalMass q y s
          if c = 0 then 0 else c * Real.log c) := by
          rw [Finset.sum_neg_distrib]
  have hfiber_chain_defect (y : T) (hy : a y ≠ 0) :
      FiniteEntropy (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)) -
          FiniteConditionalEntropy (fiberLaw y hy) =
        FiniteEntropy (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1)) +
          FiniteEntropy (FiniteMarginalRight (fiberLaw y hy)) -
            FiniteEntropy (fiberLaw y hy) := by
    have hchain := EntropyPairChainRule (fiberLaw y hy)
    linarith
  let fiberLeftEntropy : T → ℝ := fun y =>
    if hy : a y = 0 then 0
    else FiniteEntropy (FinitePushforward (fiberLaw y hy) (fun xu : S × U => xu.1))
  have hq_condEntropy_as_fibers :
      FiniteConditionalEntropy q =
        (Finset.univ : Finset T).sum fun y => a y * fiberLeftEntropy y := by
    unfold FiniteConditionalEntropy fiberLeftEntropy
    apply Finset.sum_congr rfl
    intro y _hy_mem
    by_cases hy0 : a y = 0
    · rw [hq_right_mass y]
      simp [hy0]
    · rw [hq_right_mass y]
      rw [dif_neg hy0]
      rw [hEntropy_fiber_left y hy0]
  let fiberCondEntropy : T → ℝ := fun y =>
    if hy : a y = 0 then 0 else FiniteConditionalEntropy (fiberLaw y hy)
  have hpYZ_zero_of_a_zero (y : T) (hy : a y = 0) (u : U) :
      pYZ.mass (u, y) = 0 := by
    have hmarg_sum :
        (FiniteMarginalRight pYZ).mass y =
          (Finset.univ : Finset U).sum fun u => pYZ.mass (u, y) := by
      unfold FiniteMarginalRight FinitePushforward
      simp only
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z hz
        simp
      · intro z₁ hz₁ z₂ hz₂ h
        rcases z₁ with ⟨u₁, y₁⟩
        rcases z₂ with ⟨u₂, y₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
        subst y₁
        subst y₂
        simpa using h
      · intro u hu
        exact ⟨(u, y), by simp, rfl⟩
      · intro z hz
        rcases z with ⟨u, y'⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        subst y'
        rfl
    have hsum_zero :
        (Finset.univ : Finset U).sum (fun u => pYZ.mass (u, y)) = 0 := by
      rw [← hmarg_sum, hpYZ_right_mass y, hy]
    have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset U)) (f := fun u => pYZ.mass (u, y))
      (by intro u _hu; exact pYZ.nonneg (u, y))).mp hsum_zero
    exact hall_zero u (Finset.mem_univ u)
  have hp_condEntropy_as_fibers :
      FiniteConditionalEntropy p =
        (Finset.univ : Finset T).sum fun y => a y * fiberCondEntropy y := by
    unfold FiniteConditionalEntropy fiberCondEntropy
    calc
      (Finset.univ : Finset (T × U)).sum
          (fun yu =>
            (FiniteMarginalRight p).mass yu *
              -((Finset.univ : Finset S).sum fun s =>
                let c := FiniteConditionalMass p yu s
                if c = 0 then 0 else c * Real.log c)) =
        (Finset.univ : Finset T).sum fun y =>
          (Finset.univ : Finset U).sum fun u =>
            (FiniteMarginalRight p).mass (y, u) *
              -((Finset.univ : Finset S).sum fun s =>
                let c := FiniteConditionalMass p (y, u) s
                if c = 0 then 0 else c * Real.log c) := by
          simpa using
            (Fintype.sum_prod_type'
              (γ := ℝ) (α₁ := T) (α₂ := U)
              (fun y u =>
                (FiniteMarginalRight p).mass (y, u) *
                  -((Finset.univ : Finset S).sum fun s =>
                    let c := FiniteConditionalMass p (y, u) s
                    if c = 0 then 0 else c * Real.log c)))
      _ =
        (Finset.univ : Finset T).sum fun y =>
          a y *
            if hy : a y = 0 then 0 else FiniteConditionalEntropy (fiberLaw y hy) := by
          apply Finset.sum_congr rfl
          intro y _hy_mem
          by_cases hy0 : a y = 0
          · simp [hy0]
            apply Finset.sum_eq_zero
            intro u _hu
            have hpYZ0 : pYZ.mass (u, y) = 0 := hpYZ_zero_of_a_zero y hy0 u
            rw [hp_right_mass_pair y u, hpYZ0]
            simp
          · simp [hy0]
            unfold FiniteConditionalEntropy
            rw [Finset.mul_sum]
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl
            intro u _hu
            have hpYZ_cond :
                FiniteConditionalMass pYZ y u = pYZ.mass (u, y) / a y := by
              unfold FiniteConditionalMass
              have hyz : (FiniteMarginalRight pYZ).mass y ≠ 0 := by
                simpa [hpYZ_right_mass y] using hy0
              rw [if_neg hyz, hpYZ_right_mass y]
            have hinner :
                (Finset.univ : Finset S).sum
                    (fun s =>
                      if FiniteConditionalMass (fiberLaw y hy0) u s = 0 then 0
                      else
                        FiniteConditionalMass (fiberLaw y hy0) u s *
                          Real.log (FiniteConditionalMass (fiberLaw y hy0) u s)) =
                  (Finset.univ : Finset S).sum
                    (fun s =>
                      if FiniteConditionalMass p (y, u) s = 0 then 0
                      else
                        FiniteConditionalMass p (y, u) s *
                          Real.log (FiniteConditionalMass p (y, u) s)) := by
              apply Finset.sum_congr rfl
              intro s _hs
              rw [hfiber_cond_mass y hy0 u s]
            rw [hfiber_right_mass y hy0 u, hpYZ_cond, ← hp_right_mass_pair y u, hinner]
            ring_nf
            field_simp [hy0]
  have hconditional_defect_sum :
      FiniteConditionalEntropy q - FiniteConditionalEntropy p =
        (Finset.univ : Finset T).sum fun y =>
          a y * (fiberLeftEntropy y - fiberCondEntropy y) := by
    rw [hq_condEntropy_as_fibers, hp_condEntropy_as_fibers]
    calc
      (Finset.univ : Finset T).sum (fun y => a y * fiberLeftEntropy y) -
          (Finset.univ : Finset T).sum (fun y => a y * fiberCondEntropy y) =
        (Finset.univ : Finset T).sum fun y =>
          (a y * fiberLeftEntropy y) - (a y * fiberCondEntropy y) := by
          rw [Finset.sum_sub_distrib]
      _ =
        (Finset.univ : Finset T).sum fun y =>
          a y * (fiberLeftEntropy y - fiberCondEntropy y) := by
          apply Finset.sum_congr rfl
          intro y _hy
          ring
  have hpY_mass (y : T) :
      (FinitePushforward p (fun x : S × (T × U) => x.2.1)).mass y = a y := by
    calc
      (FinitePushforward p (fun x : S × (T × U) => x.2.1)).mass y =
          (Finset.univ : Finset (S × U)).sum fun xu => p.mass (xu.1, (y, xu.2)) := by
        unfold FinitePushforward
        simp only
        refine Finset.sum_bij (fun z _ => (z.1, z.2.2)) ?_ ?_ ?_ ?_
        · intro z hz
          simp
        · intro z₁ hz₁ z₂ hz₂ h
          rcases z₁ with ⟨s₁, y₁, u₁⟩
          rcases z₂ with ⟨s₂, y₂, u₂⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          injection h with hs hu
          subst y₁
          subst y₂
          simp only at hs hu
          subst s₂
          subst u₂
          rfl
        · intro xu hxu
          exact ⟨(xu.1, (y, xu.2)), by simp, rfl⟩
        · intro z hz
          rcases z with ⟨s, y', u⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          subst y'
          rfl
      _ = a y := by
        rw [ha_eq_sum y]
        apply Finset.sum_congr rfl
        intro xu _hxu
        rcases xu with ⟨s, u⟩
        rw [hpy_mass]
  have hTwo :
      ∀ (r : FiniteProbabilityLaw (S × U)),
        FiniteConditionalEntropy r ≤ FiniteEntropy (FinitePushforward r Prod.fst) ∧
        (FiniteConditionalEntropy r = FiniteEntropy (FinitePushforward r Prod.fst) ↔
          ∀ a b, r.mass (a, b) =
            (FinitePushforward r Prod.fst).mass a * (FiniteMarginalRight r).mass b) := by
    intro r
    let rAug : FiniteProbabilityLaw (S × (U × Unit)) := {
      mass := fun x => r.mass (x.1, x.2.1)
      nonneg := by
        intro x
        exact r.nonneg (x.1, x.2.1)
      total := by
        calc
          (Finset.univ : Finset (S × (U × Unit))).sum
              (fun x => r.mass (x.1, x.2.1)) =
            (Finset.univ : Finset S).sum fun a =>
              (Finset.univ : Finset (U × Unit)).sum fun bp =>
                r.mass (a, bp.1) := by
              simpa using
                (Fintype.sum_prod_type'
                  (γ := ℝ) (α₁ := S) (α₂ := U × Unit)
                  (fun a bp => r.mass (a, bp.1)))
          _ =
            (Finset.univ : Finset S).sum fun a =>
              (Finset.univ : Finset U).sum fun b =>
                (Finset.univ : Finset Unit).sum fun _ => r.mass (a, b) := by
              simpa using
                congrArg (fun z =>
                  (Finset.univ : Finset S).sum fun a => z a)
                  (funext fun a =>
                    Fintype.sum_prod_type'
                      (γ := ℝ) (α₁ := U) (α₂ := Unit)
                      (fun b _ => r.mass (a, b)))
          _ = (Finset.univ : Finset S).sum fun a =>
              (Finset.univ : Finset U).sum fun b => r.mass (a, b) := by
              simp
          _ = (Finset.univ : Finset (S × U)).sum (fun ab => r.mass ab) := by
              simpa using
                (Fintype.sum_prod_type'
                  (γ := ℝ) (α₁ := S) (α₂ := U)
                  (fun a b => r.mass (a, b))).symm
          _ = 1 := r.total
    }
    let rq : FiniteProbabilityLaw (S × U) :=
      FinitePushforward rAug (fun x : S × (U × Unit) => (x.1, x.2.1))
    have hrq_mass (ab : S × U) : rq.mass ab = r.mass ab := by
      unfold rq rAug FinitePushforward
      simp only
      refine Finset.sum_eq_single (ab.1, (ab.2, ())) ?_ ?_
      · intro z hz hzne
        rcases z with ⟨a, b, u⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        cases hz
        cases u
        exact (hzne rfl).elim
      · intro hnot
        simp at hnot
    have hright := ConditioningReducesEntropyRight rAug
    have hleftAug_mass (a : S) :
        (FiniteMarginalLeft rAug).mass a =
          (FinitePushforward r Prod.fst).mass a := by
      unfold FiniteMarginalLeft FinitePushforward rAug
      simp only
      calc
        ((Finset.univ : Finset (S × (U × Unit))).filter (fun x => x.1 = a)).sum
            (fun x => r.mass (x.1, x.2.1)) =
          (Finset.univ : Finset (U × Unit)).sum fun bu => r.mass (a, bu.1) := by
            refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
            · intro x hx
              simp
            · intro x hx y hy hxy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              ext
              · exact hx.trans hy.symm
              · exact congrArg Prod.fst hxy
            · intro bu hbu
              exact ⟨(a, bu), by simp, rfl⟩
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases x with ⟨a', b⟩
              simp only at hx
              subst a'
              rfl
        _ = (Finset.univ : Finset U).sum fun b => r.mass (a, b) := by
            simpa using
              (Fintype.sum_prod_type'
                (γ := ℝ) (α₁ := U) (α₂ := Unit)
                (fun b _ => r.mass (a, b)))
        _ =
          ((Finset.univ : Finset (S × U)).filter (fun x => x.1 = a)).sum r.mass := by
            symm
            refine Finset.sum_bij (fun x _ => x.2) ?_ ?_ ?_ ?_
            · intro x hx
              simp
            · intro x hx y hy hxy
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
              ext
              · exact hx.trans hy.symm
              · exact hxy
            · intro b hb
              exact ⟨(a, b), by simp, rfl⟩
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
              rcases x with ⟨a', b⟩
              simp only at hx
              subst a'
              rfl
    have hleftEntropy :
        FiniteEntropy (FiniteMarginalLeft rAug) =
          FiniteEntropy (FinitePushforward r Prod.fst) := by
      unfold FiniteEntropy
      apply Finset.sum_congr rfl
      intro a _ha
      rw [hleftAug_mass a]
    have hrq_right_mass (b : U) :
        (FiniteMarginalRight rq).mass b = (FiniteMarginalRight r).mass b := by
      unfold FiniteMarginalRight FinitePushforward
      simp only
      calc
        ((Finset.univ : Finset (S × U)).filter (fun x => x.2 = b)).sum rq.mass =
          ((Finset.univ : Finset (S × U)).filter (fun x => x.2 = b)).sum r.mass := by
            apply Finset.sum_congr rfl
            intro ab _hab
            rw [hrq_mass ab]
        _ = ((Finset.univ : Finset (S × U)).filter (fun x => x.2 = b)).sum r.mass := rfl
    have hrq_left_mass (a : S) :
        (FiniteMarginalLeft rq).mass a =
          (FinitePushforward r Prod.fst).mass a := by
      unfold FiniteMarginalLeft FinitePushforward
      simp only
      calc
        ((Finset.univ : Finset (S × U)).filter (fun x => x.1 = a)).sum rq.mass =
          ((Finset.univ : Finset (S × U)).filter (fun x => x.1 = a)).sum r.mass := by
            apply Finset.sum_congr rfl
            intro ab _hab
            rw [hrq_mass ab]
        _ = ((Finset.univ : Finset (S × U)).filter (fun x => x.1 = a)).sum r.mass := rfl
    have hcond_mass (b : U) (a : S) :
        FiniteConditionalMass rq b a = FiniteConditionalMass r b a := by
      unfold FiniteConditionalMass
      rw [hrq_right_mass b, hrq_mass (a, b)]
    have hcondEntropy :
        FiniteConditionalEntropy rq = FiniteConditionalEntropy r := by
      unfold FiniteConditionalEntropy
      apply Finset.sum_congr rfl
      intro b _hb
      rw [hrq_right_mass b]
      congr 1
      apply congrArg Neg.neg
      apply Finset.sum_congr rfl
      intro a _ha
      rw [hcond_mass b a]
    constructor
    · rw [← hcondEntropy, ← hleftEntropy]
      exact hright.1
    · constructor
      · intro heq a b
        have heq' :
            FiniteConditionalEntropy rq =
              FiniteEntropy (FiniteMarginalLeft rAug) := by
          rw [hcondEntropy, hleftEntropy]
          exact heq
        have hpair : FinitePairIndependence rq := hright.2.mp heq'
        unfold FinitePairIndependence at hpair
        calc
          r.mass (a, b) = rq.mass (a, b) := (hrq_mass (a, b)).symm
          _ = (FiniteMarginalLeft rq).mass a * (FiniteMarginalRight rq).mass b := hpair a b
          _ = (FinitePushforward r Prod.fst).mass a * (FiniteMarginalRight r).mass b := by
              rw [hrq_right_mass b]
              congr 1
              exact hrq_left_mass a
      · intro hpoint
        have hpair : FinitePairIndependence rq := by
          intro a b
          calc
            rq.mass (a, b) = r.mass (a, b) := hrq_mass (a, b)
            _ = (FinitePushforward r Prod.fst).mass a * (FiniteMarginalRight r).mass b :=
                hpoint a b
            _ = (FiniteMarginalLeft rq).mass a * (FiniteMarginalRight rq).mass b := by
                rw [hrq_right_mass b]
                congr 1
                exact (hrq_left_mass a).symm
        have heq' :
            FiniteConditionalEntropy rq =
              FiniteEntropy (FiniteMarginalLeft rAug) := hright.2.mpr hpair
        rw [← hcondEntropy, ← hleftEntropy]
        exact heq'
  have hfiber_term_nonneg (y : T) :
      0 ≤ a y * (fiberLeftEntropy y - fiberCondEntropy y) := by
    by_cases hy0 : a y = 0
    · simp [hy0]
    · have ha_nonneg : 0 ≤ a y := by
        simpa [a] using (FiniteMarginalRight py).nonneg y
      have hgap_nonneg : 0 ≤ fiberLeftEntropy y - fiberCondEntropy y := by
        have hy_result := hTwo (fiberLaw y hy0)
        dsimp [fiberLeftEntropy, fiberCondEntropy]
        rw [dif_neg hy0, dif_neg hy0]
        exact sub_nonneg.mpr hy_result.1
      exact mul_nonneg ha_nonneg hgap_nonneg
  have hdefect_nonneg : 0 ≤ FiniteConditionalEntropy q - FiniteConditionalEntropy p := by
    rw [hconditional_defect_sum]
    exact Finset.sum_nonneg (fun y _hy => hfiber_term_nonneg y)
  constructor
  · exact sub_nonneg.mp hdefect_nonneg
  · constructor
    · intro heq
      have hsum_zero :
          (Finset.univ : Finset T).sum
              (fun y => a y * (fiberLeftEntropy y - fiberCondEntropy y)) = 0 := by
        rw [← hconditional_defect_sum]
        exact sub_eq_zero.mpr heq.symm
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg
        (s := (Finset.univ : Finset T))
        (f := fun y => a y * (fiberLeftEntropy y - fiberCondEntropy y))
        (fun y _hy => hfiber_term_nonneg y)).mp hsum_zero
      intro y hyY s u
      have hy : a y ≠ 0 := by
        intro hay
        exact hyY (by rw [hpY_mass y, hay])
      have ha_pos : 0 < a y :=
        lt_of_le_of_ne (by simpa [a] using (FiniteMarginalRight py).nonneg y) (Ne.symm hy)
      have hgap_zero : fiberLeftEntropy y - fiberCondEntropy y = 0 := by
        have ht := hterm_zero y (Finset.mem_univ y)
        exact (mul_eq_zero.mp ht).resolve_left ha_pos.ne'
      have heq_fiber :
          FiniteConditionalEntropy (fiberLaw y hy) =
            FiniteEntropy (FinitePushforward (fiberLaw y hy) Prod.fst) := by
        dsimp [fiberLeftEntropy, fiberCondEntropy] at hgap_zero
        rw [dif_neg hy, dif_neg hy] at hgap_zero
        exact (sub_eq_zero.mp hgap_zero).symm
      have hpoint := (hTwo (fiberLaw y hy)).2.mp heq_fiber
      calc
        FiniteConditionalMass py y (s, u) = (fiberLaw y hy).mass (s, u) := rfl
        _ =
          (FinitePushforward (fiberLaw y hy) Prod.fst).mass s *
            (FiniteMarginalRight (fiberLaw y hy)).mass u := hpoint s u
        _ =
          FiniteConditionalMass q y s * FiniteConditionalMass pYZ y u := by
            rw [hfiber_left_mass y hy s, hfiber_right_mass y hy u]
    · intro hind
      have hterm_zero (y : T) :
          a y * (fiberLeftEntropy y - fiberCondEntropy y) = 0 := by
        by_cases hy0 : a y = 0
        · simp [hy0]
        · have hpoint :
            ∀ s u, (fiberLaw y hy0).mass (s, u) =
              (FinitePushforward (fiberLaw y hy0) Prod.fst).mass s *
                (FiniteMarginalRight (fiberLaw y hy0)).mass u := by
            intro s u
            calc
              (fiberLaw y hy0).mass (s, u) =
                  FiniteConditionalMass py y (s, u) := rfl
              _ =
                  FiniteConditionalMass q y s * FiniteConditionalMass pYZ y u := by
                    have hyY : (FinitePushforward p (fun x : S × (T × U) => x.2.1)).mass y ≠ 0 := by
                      simpa [hpY_mass y] using hy0
                    exact hind y hyY s u
              _ =
                  (FinitePushforward (fiberLaw y hy0) Prod.fst).mass s *
                    (FiniteMarginalRight (fiberLaw y hy0)).mass u := by
                    rw [hfiber_left_mass y hy0 s, hfiber_right_mass y hy0 u]
          have heq_fiber :
              FiniteConditionalEntropy (fiberLaw y hy0) =
                FiniteEntropy (FinitePushforward (fiberLaw y hy0) Prod.fst) :=
            (hTwo (fiberLaw y hy0)).2.mpr hpoint
          dsimp [fiberLeftEntropy, fiberCondEntropy]
          rw [dif_neg hy0, dif_neg hy0]
          have hgap :
              FiniteEntropy (FinitePushforward (fiberLaw y hy0) Prod.fst) -
                  FiniteConditionalEntropy (fiberLaw y hy0) = 0 :=
            sub_eq_zero.mpr heq_fiber.symm
          rw [hgap, mul_zero]
      have hsum_zero :
          (Finset.univ : Finset T).sum
              (fun y => a y * (fiberLeftEntropy y - fiberCondEntropy y)) = 0 := by
        apply Finset.sum_eq_zero
        intro y _hy
        exact hterm_zero y
      have hdiff_zero : FiniteConditionalEntropy q - FiniteConditionalEntropy p = 0 := by
        rw [hconditional_defect_sum, hsum_zero]
      exact (sub_eq_zero.mp hdiff_zero).symm

end EntropyMethodsFormalization
