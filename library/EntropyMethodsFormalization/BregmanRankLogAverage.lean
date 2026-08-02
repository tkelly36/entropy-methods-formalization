import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Intervals
import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanRankLogAverage]
lemma BregmanRankLogAverage {r : ℕ} (_hr : 0 < r) :
    ((Finset.Icc 1 r).sum fun s => Real.log (s : ℝ)) / (r : ℝ) =
      Real.log (Nat.factorial r : ℝ) / (r : ℝ) := by
-- BODY
  have hsum :
      ∀ r : ℕ,
        ((Finset.Icc 1 r).sum fun s => Real.log (s : ℝ)) =
          Real.log (Nat.factorial r : ℝ) := by
    intro r
    induction r with
    | zero =>
        simp
    | succ r ih =>
        rw [Finset.sum_Icc_succ_top]
        · rw [ih, Nat.factorial_succ]
          rw [Nat.cast_mul]
          rw [Real.log_mul]
          · ring
          · exact_mod_cast Nat.succ_ne_zero r
          · exact_mod_cast Nat.factorial_ne_zero r
        · omega
  rw [hsum]

end EntropyMethodsFormalization
