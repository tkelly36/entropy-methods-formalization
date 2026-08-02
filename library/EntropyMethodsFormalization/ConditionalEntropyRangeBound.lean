import EntropyMethodsFormalization.ConditionalFiberRestrictedEntropyRange
import EntropyMethodsFormalization.EntropyRangeBound
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditionalEntropyRangeBound]
theorem ConditionalEntropyRangeBound {S T : Type*} [Fintype S] [Fintype T]
    (p : FiniteProbabilityLaw (S × T)) (A : T → Finset S)
    (h_nonempty : ∀ t, (FiniteMarginalRight p).mass t ≠ 0 → (A t).Nonempty)
    (h_support : ∀ t s, (FiniteMarginalRight p).mass t ≠ 0 →
      FiniteConditionalMass p t s ≠ 0 → s ∈ A t) :
    FiniteConditionalEntropy p ≤
      (Finset.univ : Finset T).sum fun t =>
        (FiniteMarginalRight p).mass t * Real.log ((A t).card : ℝ) := by
-- BODY
  classical
  unfold FiniteConditionalEntropy
  refine Finset.sum_le_sum ?_
  intro t ht
  by_cases hm : (FiniteMarginalRight p).mass t = 0
  · simp [hm]
  · obtain ⟨q, hmass, hent, hbound⟩ :=
      ConditionalFiberRestrictedEntropyRange (p := p) (A := A t) (t := t)
        (h_nonempty t hm) hm (fun s hc => h_support t s hm hc)
    have hfiber_bound :
        (-(Finset.univ : Finset S).sum fun s =>
          let c := FiniteConditionalMass p t s
          if c = 0 then 0 else c * Real.log c) ≤ Real.log ((A t).card : ℝ) := by
      rw [← hent]
      exact hbound
    exact mul_le_mul_of_nonneg_left hfiber_bound ((FiniteMarginalRight p).nonneg t)

end EntropyMethodsFormalization
