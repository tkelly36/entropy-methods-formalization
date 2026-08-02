import EntropyMethodsFormalization.Preamble

namespace EntropyMethodsFormalization

-- [TABLET NODE: RealLogOneSubInvLe]
theorem RealLogOneSubInvLe {u : ℝ} (hu : 0 < u) :
    1 - u⁻¹ ≤ Real.log u ∧ (Real.log u = 1 - u⁻¹ ↔ u = 1) := by
-- BODY
  constructor
  · exact Real.one_sub_inv_le_log_of_pos hu
  · constructor
    · intro h
      by_contra hne
      have hinvne : u⁻¹ ≠ 1 := by
        intro hinv
        apply hne
        calc
          u = (u⁻¹)⁻¹ := by rw [inv_inv]
          _ = 1 := by rw [hinv, inv_one]
      have hlt : Real.log (u⁻¹) < u⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (inv_pos.mpr hu) hinvne
      rw [Real.log_inv] at hlt
      linarith
    · intro hu_one
      subst u
      norm_num

end EntropyMethodsFormalization
