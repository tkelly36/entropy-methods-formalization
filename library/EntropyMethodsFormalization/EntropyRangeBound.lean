import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.EntropyRelativeUniform
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.RelativeEntropyNonnegative
import EntropyMethodsFormalization.UniformProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyRangeBound]
theorem EntropyRangeBound {S : Type*} [Fintype S] [Nonempty S]
    (p : FiniteProbabilityLaw S) :
    0 ≤ FiniteEntropy p ∧
      FiniteEntropy p ≤ Real.log (Fintype.card S : ℝ) ∧
      (FiniteEntropy p = Real.log (Fintype.card S : ℝ) ↔
        ∀ s : S, p.mass s = ((Fintype.card S : ℝ)⁻¹)) := by
-- BODY
  classical
  have hunif_ac : AbsolutelyContinuous p (UniformProbabilityLaw S) := by
    intro s hs
    exfalso
    have hcard_pos_nat : 0 < Fintype.card S := Fintype.card_pos_iff.mpr inferInstance
    have hcard_pos : 0 < (Fintype.card S : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
    have hinv_pos : 0 < ((Fintype.card S : ℝ)⁻¹) := inv_pos.mpr hcard_pos
    have hzero : ((Fintype.card S : ℝ)⁻¹) = 0 := by
      change ((Fintype.card S : ℝ)⁻¹) = 0 at hs
      exact hs
    exact (ne_of_gt hinv_pos) hzero
  have hrel := RelativeEntropyNonnegative p (UniformProbabilityLaw S) hunif_ac
  have hent := EntropyRelativeUniform p hunif_ac
  have hupper : FiniteEntropy p ≤ Real.log (Fintype.card S : ℝ) := by
    rw [hent]
    linarith [hrel.1]
  have heq : FiniteEntropy p = Real.log (Fintype.card S : ℝ) ↔
      ∀ s : S, p.mass s = ((Fintype.card S : ℝ)⁻¹) := by
    rw [hent]
    constructor
    · intro h
      have hD0 : FiniteRelativeEntropy p (UniformProbabilityLaw S) hunif_ac = 0 := by
        linarith
      exact hrel.2.mp hD0
    · intro hmass
      have hD0 : FiniteRelativeEntropy p (UniformProbabilityLaw S) hunif_ac = 0 := by
        exact hrel.2.mpr (by simpa [UniformProbabilityLaw] using hmass)
      rw [hD0]
      ring
  have hmass_le_one : ∀ s : S, p.mass s ≤ 1 := by
    intro s
    have hsum_nonneg : 0 ≤ (Finset.univ.erase s).sum p.mass := by
      exact Finset.sum_nonneg (by intro t ht; exact p.nonneg t)
    have hsum_split : (Finset.univ : Finset S).sum p.mass =
        p.mass s + (Finset.univ.erase s).sum p.mass := by
      rw [Finset.sum_eq_add_sum_diff_singleton s p.mass (by simp)]
      simp [Finset.sdiff_singleton_eq_erase]
    have : p.mass s + (Finset.univ.erase s).sum p.mass = 1 := by
      rw [← hsum_split, p.total]
    linarith
  have hlower : 0 ≤ FiniteEntropy p := by
    unfold FiniteEntropy
    exact Finset.sum_nonneg (by
      intro s hs
      by_cases h0 : p.mass s = 0
      · simp [h0]
      · rw [if_neg h0]
        have hmul_nonpos : p.mass s * Real.log (p.mass s) ≤ 0 :=
          Real.mul_log_nonpos (p.nonneg s) (hmass_le_one s)
        nlinarith)
  exact ⟨hlower, hupper, heq⟩

end EntropyMethodsFormalization
