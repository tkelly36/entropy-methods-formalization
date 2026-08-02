import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteCrossEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.RelativeCrossEntropy
import EntropyMethodsFormalization.UniformProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyRelativeUniform]
lemma EntropyRelativeUniform {S : Type*} [Fintype S] [Nonempty S]
    (q : FiniteProbabilityLaw S)
    (h : AbsolutelyContinuous q (UniformProbabilityLaw S)) :
    FiniteEntropy q =
      Real.log (Fintype.card S : ℝ) -
        FiniteRelativeEntropy q (UniformProbabilityLaw S) h := by
-- BODY
  have hcross :
      FiniteCrossEntropy q (UniformProbabilityLaw S) h =
        Real.log (Fintype.card S : ℝ) := by
    unfold FiniteCrossEntropy
    calc
      (Finset.univ : Finset S).sum (fun s =>
          if q.mass s = 0 then 0
          else -q.mass s * Real.log ((UniformProbabilityLaw S).mass s))
          = (Finset.univ : Finset S).sum
              (fun s => q.mass s * Real.log (Fintype.card S : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro s _hs
        by_cases hq : q.mass s = 0
        · simp [hq]
        · simp [hq, UniformProbabilityLaw, Real.log_inv]
      _ = ((Finset.univ : Finset S).sum fun s => q.mass s) *
            Real.log (Fintype.card S : ℝ) := by
        rw [Finset.sum_mul]
      _ = Real.log (Fintype.card S : ℝ) := by
        rw [q.total]
        ring
  rw [RelativeCrossEntropy]
  rw [hcross]
  ring

end EntropyMethodsFormalization
