import EntropyMethodsFormalization.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

namespace EntropyMethodsFormalization

-- [TABLET NODE: BinaryEntropyMonotoneHalf]
theorem BinaryEntropyMonotoneHalf {p q : ℝ}
    (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ (1 : ℝ) / 2) :
    BinaryEntropy p ≤ BinaryEntropy q := by
-- BODY
  have hmono : MonotoneOn Real.binEntropy (Set.Icc 0 (2⁻¹ : ℝ)) :=
    Real.binEntropy_strictMonoOn.monotoneOn
  have hp_mem : p ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by
    constructor
    · exact hp0
    · calc
        p ≤ q := hpq
        _ ≤ (1 : ℝ) / 2 := hq
        _ = 2⁻¹ := by norm_num
  have hq_mem : q ∈ Set.Icc (0 : ℝ) (2⁻¹ : ℝ) := by
    constructor
    · exact hp0.trans hpq
    · simpa [one_div] using hq
  have h := hmono hp_mem hq_mem hpq
  rwa [show BinaryEntropy p = Real.binEntropy p by
        simp [BinaryEntropy, Real.binEntropy, Real.log_inv, mul_neg, sub_eq_add_neg],
      show BinaryEntropy q = Real.binEntropy q by
        simp [BinaryEntropy, Real.binEntropy, Real.log_inv, mul_neg, sub_eq_add_neg]]

end EntropyMethodsFormalization
