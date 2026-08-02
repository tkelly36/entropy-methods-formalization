import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteLogJensen]
theorem FiniteLogJensen {ι : Type*} [Fintype ι]
    (w x : ι → ℝ)
    (hw : ∀ i : ι, 0 ≤ w i)
    (hsum : (Finset.univ : Finset ι).sum w = 1)
    (hx : ∀ i : ι, 0 < x i) :
    (Finset.univ : Finset ι).sum (fun i => w i * Real.log (x i)) ≤
      Real.log ((Finset.univ : Finset ι).sum (fun i => w i * x i)) := by
-- BODY
  classical
  have hJ :=
    strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (t := (Finset.univ : Finset ι)) (w := w) (p := x)
      (fun i _ => hw i) (by simpa using hsum)
      (fun i _ => hx i)
  simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hJ

end EntropyMethodsFormalization
