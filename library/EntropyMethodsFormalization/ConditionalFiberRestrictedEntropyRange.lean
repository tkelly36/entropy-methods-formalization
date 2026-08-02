import EntropyMethodsFormalization.EntropyRangeBound
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditionalFiberRestrictedEntropyRange]
theorem ConditionalFiberRestrictedEntropyRange {S T : Type*} [Fintype S] [DecidableEq S]
    [Fintype T] (p : FiniteProbabilityLaw (S × T)) (A : Finset S) (t : T)
    (h_nonempty : A.Nonempty)
    (h_pos : (FiniteMarginalRight p).mass t ≠ 0)
    (h_support : ∀ s, FiniteConditionalMass p t s ≠ 0 → s ∈ A) :
    ∃ q : FiniteProbabilityLaw {s : S // s ∈ A},
      (∀ (s : S) (hs : s ∈ A), q.mass ⟨s, hs⟩ = FiniteConditionalMass p t s) ∧
      FiniteEntropy q =
        (-(Finset.univ : Finset S).sum fun s =>
          let c := FiniteConditionalMass p t s
          if c = 0 then 0 else c * Real.log c) ∧
      FiniteEntropy q ≤ Real.log (A.card : ℝ) := by
-- BODY
  classical
  letI : Nonempty {s : S // s ∈ A} := by
    rcases h_nonempty with ⟨s, hs⟩
    exact ⟨⟨s, hs⟩⟩
  have hmargin_pos : 0 < (FiniteMarginalRight p).mass t := by
    have hnonneg : 0 ≤ (FiniteMarginalRight p).mass t := (FiniteMarginalRight p).nonneg t
    exact lt_of_le_of_ne' hnonneg h_pos
  have hcond_nonneg : ∀ s, 0 ≤ FiniteConditionalMass p t s := by
    intro s
    unfold FiniteConditionalMass
    rw [if_neg h_pos]
    exact div_nonneg (p.nonneg (s, t)) (le_of_lt hmargin_pos)
  have hmargin_eq_sum :
      (FiniteMarginalRight p).mass t = (Finset.univ : Finset S).sum (fun s => p.mass (s, t)) := by
    unfold FiniteMarginalRight FinitePushforward
    simp only
    symm
    refine Finset.sum_bij (fun s _ => (s, t)) ?_ ?_ ?_ ?_
    · intro s hs
      simp
    · intro s₁ hs₁ s₂ hs₂ h
      simpa using congrArg Prod.fst h
    · intro x hx
      refine ⟨x.1, by simp, ?_⟩
      cases x with
      | mk x₁ x₂ =>
          simp at hx ⊢
          exact hx.symm
    · intro s hs
      rfl
  have hcond_total_full :
      (Finset.univ : Finset S).sum (fun s => FiniteConditionalMass p t s) = 1 := by
    unfold FiniteConditionalMass
    simp only [if_neg h_pos]
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← hmargin_eq_sum]
    exact mul_inv_cancel₀ h_pos
  have hsumA_eq_full :
      A.sum (fun s => FiniteConditionalMass p t s) =
        (Finset.univ : Finset S).sum (fun s => FiniteConditionalMass p t s) := by
    have hfilter := Finset.sum_filter_of_ne
      (s := (Finset.univ : Finset S))
      (f := fun s => FiniteConditionalMass p t s)
      (p := fun s => s ∈ A)
      (by
        intro s hs hne
        exact h_support s hne)
    have hfilter_eq_A :
        (Finset.univ : Finset S).filter (fun s => s ∈ A) = A := by
      ext s
      simp
    simpa [hfilter_eq_A] using hfilter
  have hcond_total_A : A.sum (fun s => FiniteConditionalMass p t s) = 1 := by
    rw [hsumA_eq_full, hcond_total_full]
  let q : FiniteProbabilityLaw {s : S // s ∈ A} :=
    { mass := fun x => FiniteConditionalMass p t x.1
      nonneg := by
        intro x
        exact hcond_nonneg x.1
      total := by
        rw [← (Finset.sum_subtype A (by intro x; simp) (fun s => FiniteConditionalMass p t s))]
        exact hcond_total_A }
  refine ⟨q, ?_, ?_, ?_⟩
  · intro s hs
    rfl
  · have hentropy_support :
        A.sum (fun s =>
            if FiniteConditionalMass p t s = 0 then 0
            else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s)) =
          (Finset.univ : Finset S).sum (fun s =>
            if FiniteConditionalMass p t s = 0 then 0
            else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s)) := by
      have hfilter := Finset.sum_filter_of_ne
        (s := (Finset.univ : Finset S))
        (f := fun s =>
          if FiniteConditionalMass p t s = 0 then 0
          else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s))
        (p := fun s => s ∈ A)
        (by
          intro s hs hne
          by_contra hsA
          have hc0 : FiniteConditionalMass p t s = 0 := by
            exact not_not.mp (mt (h_support s) hsA)
          simp [hc0] at hne)
      have hfilter_eq_A :
          (Finset.univ : Finset S).filter (fun s => s ∈ A) = A := by
        ext s
        simp
      simpa [hfilter_eq_A] using hfilter
    unfold FiniteEntropy
    calc
      (Finset.univ : Finset {s : S // s ∈ A}).sum
          (fun x => if q.mass x = 0 then 0 else -q.mass x * Real.log (q.mass x))
          =
        A.sum (fun s =>
            if FiniteConditionalMass p t s = 0 then 0
            else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s)) := by
          rw [← (Finset.sum_subtype A (by intro x; simp)
            (fun s =>
              if FiniteConditionalMass p t s = 0 then 0
              else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s)))]
      _ =
        (Finset.univ : Finset S).sum (fun s =>
            if FiniteConditionalMass p t s = 0 then 0
            else -FiniteConditionalMass p t s * Real.log (FiniteConditionalMass p t s)) := hentropy_support
      _ =
        -((Finset.univ : Finset S).sum fun s =>
          let c := FiniteConditionalMass p t s
          if c = 0 then 0 else c * Real.log c) := by
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          by_cases hc : FiniteConditionalMass p t s = 0
          · simp [hc]
          · simp [hc]
  · have hrange := EntropyRangeBound q
    have hcard_subtype : Fintype.card {s : S // s ∈ A} = A.card := by
      simp
    rw [hcard_subtype] at hrange
    exact hrange.2.1

end EntropyMethodsFormalization
