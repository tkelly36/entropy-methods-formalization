import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.EntropyPairChainRule

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyDeterministicMap]
theorem EntropyDeterministicMap {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw S) (f : S → T) :
    FiniteEntropy (FinitePushforward p f) ≤ FiniteEntropy p ∧
      (∀ g : T → S, (∀ s, p.mass s ≠ 0 → g (f s) = s) →
        FiniteEntropy p = FiniteEntropy (FinitePushforward p f)) := by
-- BODY
  classical
  let J : FiniteProbabilityLaw (S × T) := FinitePushforward p (fun s => (s, f s))
  have hJmass : ∀ x : S, ∀ y : T, J.mass (x, y) = if f x = y then p.mass x else 0 := by
    intro x y
    by_cases hxy : f x = y
    · dsimp [J, FinitePushforward]
      rw [if_pos hxy]
      refine Finset.sum_eq_single x (by
        intro s hs hsne
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hsx : s = x := by
          exact congrArg Prod.fst hs
        exact (hsne hsx).elim) (by
        intro hxnot
        exact (hxnot (by simp [hxy])).elim)
    · dsimp [J, FinitePushforward]
      rw [if_neg hxy]
      refine Finset.sum_eq_zero ?_
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hsx : s = x := congrArg Prod.fst hs
      have hy : f s = y := congrArg Prod.snd hs
      exact (hxy (by simpa [hsx] using hy)).elim
  have hJentropy : FiniteEntropy J = FiniteEntropy p := by
    unfold FiniteEntropy
    calc
      (Finset.univ : Finset (S × T)).sum
          (fun st => if J.mass st = 0 then 0 else -J.mass st * Real.log (J.mass st)) =
        (Finset.univ : Finset S).sum fun x =>
          (Finset.univ : Finset T).sum fun y =>
            if J.mass (x, y) = 0 then 0 else -J.mass (x, y) * Real.log (J.mass (x, y)) := by
          simpa using
            (Fintype.sum_prod_type'
              (γ := ℝ) (α₁ := S) (α₂ := T)
              (fun x y =>
                if J.mass (x, y) = 0 then 0 else
                  -J.mass (x, y) * Real.log (J.mass (x, y))))
      _ =
        (Finset.univ : Finset S).sum fun x =>
          if p.mass x = 0 then 0 else -p.mass x * Real.log (p.mass x) := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          calc
            (Finset.univ : Finset T).sum
                (fun y => if J.mass (x, y) = 0 then 0
                  else -J.mass (x, y) * Real.log (J.mass (x, y))) =
              if J.mass (x, f x) = 0 then 0
                else -J.mass (x, f x) * Real.log (J.mass (x, f x)) := by
                refine Finset.sum_eq_single
                  (s := (Finset.univ : Finset T))
                  (f := fun y => if J.mass (x, y) = 0 then 0
                    else -J.mass (x, y) * Real.log (J.mass (x, y)))
                  (f x) (by
                  intro y hy hyne
                  have hne : f x ≠ y := by
                    intro h
                    exact hyne h.symm
                  change (if J.mass (x, y) = 0 then 0
                    else -J.mass (x, y) * Real.log (J.mass (x, y))) = 0
                  rw [hJmass x y, if_neg hne]
                  simp) (by
                  intro hnot
                  exact (hnot (by simp)).elim)
            _ = if p.mass x = 0 then 0 else -p.mass x * Real.log (p.mass x) := by
              rw [hJmass x (f x), if_pos rfl]
  have hrightmass :
      ∀ y : T, (FiniteMarginalRight J).mass y =
        (Finset.univ : Finset S).sum (fun x => J.mass (x, y)) := by
    intro y
    dsimp [FiniteMarginalRight, FinitePushforward]
    refine Finset.sum_bij (fun st _ => st.1) (by
      intro st hst
      simp
    ) (by
      intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      ext
      · exact hab
      · exact ha.trans hb.symm
    ) (by
      intro x hx
      exact ⟨(x, y), by simp, rfl⟩
    ) (by
      intro st hst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst
      cases st with
      | mk x y' =>
          simp only at hst
          subst hst
          rfl
    )
  have hmarg_mass :
      ∀ y : T, (FiniteMarginalRight J).mass y = (FinitePushforward p f).mass y := by
    intro y
    rw [hrightmass y]
    dsimp [FinitePushforward]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro x hx
    rw [hJmass x y]
  have hmarg_entropy :
      FiniteEntropy (FiniteMarginalRight J) = FiniteEntropy (FinitePushforward p f) := by
    unfold FiniteEntropy
    refine Finset.sum_congr rfl ?_
    intro y hy
    rw [hmarg_mass y]
  have hchain := EntropyPairChainRule J
  have hchain' :
      FiniteEntropy J =
        FiniteEntropy (FinitePushforward p f) + FiniteConditionalEntropy J := by
    rw [hchain, hmarg_entropy]
  have hcond_nonneg : 0 ≤ FiniteConditionalEntropy J := by
    unfold FiniteConditionalEntropy
    refine Finset.sum_nonneg ?_
    intro y hy
    by_cases hy0 : (FiniteMarginalRight J).mass y = 0
    · simp [hy0]
    · have hypos : 0 < (FiniteMarginalRight J).mass y := by
        exact lt_of_le_of_ne ((FiniteMarginalRight J).nonneg y) (Ne.symm hy0)
      have hfiber_nonneg :
          0 ≤
            (-(Finset.univ : Finset S).sum fun x =>
              let c := FiniteConditionalMass J y x
              if c = 0 then 0 else c * Real.log c) := by
        rw [neg_nonneg]
        refine Finset.sum_nonpos ?_
        intro x hx
        by_cases hc0 : FiniteConditionalMass J y x = 0
        · simp [hc0]
        · have hc_nonneg : 0 ≤ FiniteConditionalMass J y x := by
            simp [FiniteConditionalMass, hy0, div_nonneg (J.nonneg (x, y)) ((FiniteMarginalRight J).nonneg y)]
          have hc_pos : 0 < FiniteConditionalMass J y x :=
            lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
          have hsum_cond :
              (Finset.univ : Finset S).sum (fun x => FiniteConditionalMass J y x) = 1 := by
            simp [FiniteConditionalMass, hy0]
            change
              (Finset.univ : Finset S).sum
                  (fun x => J.mass (x, y) * ((FiniteMarginalRight J).mass y)⁻¹) = 1
            rw [← Finset.sum_mul]
            rw [← div_eq_mul_inv, ← hrightmass y, div_self hy0]
          have hc_le_one : FiniteConditionalMass J y x ≤ 1 := by
            have hterm_le_sum :
                FiniteConditionalMass J y x ≤
                  (Finset.univ : Finset S).sum (fun z => FiniteConditionalMass J y z) := by
              exact Finset.single_le_sum
                (fun z hz => by
                  simp [FiniteConditionalMass, hy0,
                    div_nonneg (J.nonneg (z, y)) ((FiniteMarginalRight J).nonneg y)])
                (by simp)
            simpa [hsum_cond] using hterm_le_sum
          have hlog_nonpos : Real.log (FiniteConditionalMass J y x) ≤ 0 := by
            simpa using Real.log_nonpos hc_pos.le hc_le_one
          have hmul_nonpos :
              FiniteConditionalMass J y x * Real.log (FiniteConditionalMass J y x) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos hc_nonneg hlog_nonpos
          simpa [hc0] using hmul_nonpos
      exact mul_nonneg ((FiniteMarginalRight J).nonneg y) hfiber_nonneg
  have hineq : FiniteEntropy (FinitePushforward p f) ≤ FiniteEntropy p := by
    calc
      FiniteEntropy (FinitePushforward p f) ≤
          FiniteEntropy (FinitePushforward p f) + FiniteConditionalEntropy J := by
        exact le_add_of_nonneg_right hcond_nonneg
      _ = FiniteEntropy J := by
        exact hchain'.symm
      _ = FiniteEntropy p := hJentropy
  refine ⟨hineq, ?_⟩
  intro g hg
  have hcond_zero : FiniteConditionalEntropy J = 0 := by
    unfold FiniteConditionalEntropy
    refine Finset.sum_eq_zero ?_
    intro y hy
    by_cases hy0 : (FiniteMarginalRight J).mass y = 0
    · simp [hy0]
    · have hsum_cond :
          (Finset.univ : Finset S).sum (fun x => FiniteConditionalMass J y x) = 1 := by
        simp [FiniteConditionalMass, hy0]
        change
          (Finset.univ : Finset S).sum
              (fun x => J.mass (x, y) * ((FiniteMarginalRight J).mass y)⁻¹) = 1
        rw [← Finset.sum_mul]
        rw [← div_eq_mul_inv, ← hrightmass y, div_self hy0]
      have hcond_zero_of_ne :
          ∀ x : S, x ≠ g y → FiniteConditionalMass J y x = 0 := by
        intro x hxne
        have hJxy_zero : J.mass (x, y) = 0 := by
          by_cases hfy : f x = y
          · by_cases hpx0 : p.mass x = 0
            · rw [hJmass x y, if_pos hfy, hpx0]
            · have hgx : g (f x) = x := hg x hpx0
              have hgyx : g y = x := by
                simpa [hfy] using hgx
              exact (hxne hgyx.symm).elim
          · rw [hJmass x y, if_neg hfy]
        simp [FiniteConditionalMass, hy0, hJxy_zero]
      have hcond_at_g : FiniteConditionalMass J y (g y) = 1 := by
        have hsum_single :
            (Finset.univ : Finset S).sum (fun x => FiniteConditionalMass J y x) =
              FiniteConditionalMass J y (g y) := by
          refine Finset.sum_eq_single (g y) ?_ ?_
          · intro x hx hxne
            exact hcond_zero_of_ne x hxne
          · intro hnot
            exact (hnot (by simp)).elim
        linarith
      have hfiber_sum_zero :
          (Finset.univ : Finset S).sum (fun x =>
            let c := FiniteConditionalMass J y x
            if c = 0 then 0 else c * Real.log c) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x hx
        by_cases hxg : x = g y
        · subst hxg
          simp [hcond_at_g]
        · simp [hcond_zero_of_ne x hxg]
      simp [hfiber_sum_zero]
  calc
    FiniteEntropy p = FiniteEntropy J := hJentropy.symm
    _ = FiniteEntropy (FinitePushforward p f) + FiniteConditionalEntropy J := hchain'
    _ = FiniteEntropy (FinitePushforward p f) := by simp [hcond_zero]

end EntropyMethodsFormalization
