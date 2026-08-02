import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteTelescopingSum]
theorem FiniteTelescopingSum {n : ℕ} (A B : ℕ → ℝ)
    (h0 : A 0 = 0)
    (hstep : ∀ k < n, A (k + 1) = A k + B k) :
    A n = (Finset.range n).sum B := by
-- BODY
  induction n with
  | zero =>
      simpa using h0
  | succ n ih =>
      have ih' : A n = (Finset.range n).sum B := by
        exact ih (fun k hk => hstep k (Nat.lt_trans hk (Nat.lt_succ_self n)))
      calc
        A (n + 1) = A n + B n := hstep n (Nat.lt_succ_self n)
        _ = (Finset.range n).sum B + B n := by rw [ih']
        _ = (Finset.range (n + 1)).sum B := by
          rw [Finset.sum_range_succ]

end EntropyMethodsFormalization
