import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteRelativeEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.RealLogOneSubInvLe

namespace EntropyMethodsFormalization

-- [TABLET NODE: RelativeEntropyNonnegative]
theorem RelativeEntropyNonnegative {S : Type*} [Fintype S]
    (q p : FiniteProbabilityLaw S) (h : AbsolutelyContinuous q p) :
    0 ≤ FiniteRelativeEntropy q p h ∧
      (FiniteRelativeEntropy q p h = 0 ↔ ∀ s : S, q.mass s = p.mass s) := by
-- BODY
  let gap : S → ℝ := fun s =>
    if q.mass s = 0 then p.mass s else
      q.mass s * Real.log (q.mass s / p.mass s) - (q.mass s - p.mass s)
  have hgap_nonneg : ∀ s ∈ (Finset.univ : Finset S), 0 ≤ gap s := by
    intro s _hs
    by_cases hq : q.mass s = 0
    · simp [gap, hq, p.nonneg s]
    · have hqpos : 0 < q.mass s := lt_of_le_of_ne' (q.nonneg s) hq
      have hpne : p.mass s ≠ 0 := by
        intro hpzero
        exact hq (h s hpzero)
      have hppos : 0 < p.mass s := lt_of_le_of_ne' (p.nonneg s) hpne
      dsimp [gap]
      rw [if_neg hq]
      rw [sub_nonneg]
      have hlog := (RealLogOneSubInvLe (div_pos hqpos hppos)).1
      have hmul := mul_le_mul_of_nonneg_left hlog (q.nonneg s)
      calc
        q.mass s - p.mass s = q.mass s * (1 - (q.mass s / p.mass s)⁻¹) := by
          field_simp [hq, hpne]
        _ ≤ q.mass s * Real.log (q.mass s / p.mass s) := hmul
  have hD_gap : FiniteRelativeEntropy q p h = (Finset.univ : Finset S).sum gap := by
    unfold FiniteRelativeEntropy
    dsimp [gap]
    calc
      (Finset.univ : Finset S).sum
          (fun s => if q.mass s = 0 then 0 else
            q.mass s * Real.log (q.mass s / p.mass s))
          = (Finset.univ : Finset S).sum
              (fun s =>
                if q.mass s = 0 then p.mass s else
                  q.mass s * Real.log (q.mass s / p.mass s) - (q.mass s - p.mass s))
              + (Finset.univ : Finset S).sum (fun s => q.mass s - p.mass s) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro s _hs
            by_cases hq : q.mass s = 0
            · simp [hq]
            · simp [hq]
      _ = (Finset.univ : Finset S).sum
              (fun s =>
                if q.mass s = 0 then p.mass s else
                  q.mass s * Real.log (q.mass s / p.mass s) - (q.mass s - p.mass s)) := by
            have hsumdiff :
                (Finset.univ : Finset S).sum (fun s => q.mass s - p.mass s) = 0 := by
              rw [Finset.sum_sub_distrib, q.total, p.total]
              norm_num
            rw [hsumdiff, add_zero]
  constructor
  · rw [hD_gap]
    exact Finset.sum_nonneg hgap_nonneg
  · constructor
    · intro hD0 s
      have hsumgap0 : (Finset.univ : Finset S).sum gap = 0 := by
        rwa [hD_gap] at hD0
      have hgap_zero := (Finset.sum_eq_zero_iff_of_nonneg hgap_nonneg).mp hsumgap0
      have hs0 := hgap_zero s (Finset.mem_univ s)
      by_cases hq : q.mass s = 0
      · dsimp [gap] at hs0
        rw [if_pos hq] at hs0
        rw [hq, hs0]
      · have hqpos : 0 < q.mass s := lt_of_le_of_ne' (q.nonneg s) hq
        have hpne : p.mass s ≠ 0 := by
          intro hpzero
          exact hq (h s hpzero)
        have hppos : 0 < p.mass s := lt_of_le_of_ne' (p.nonneg s) hpne
        dsimp [gap] at hs0
        rw [if_neg hq] at hs0
        have hterm_eq :
            q.mass s * Real.log (q.mass s / p.mass s) = q.mass s - p.mass s := by
          exact eq_of_sub_eq_zero hs0
        have hmul_eq :
            q.mass s * Real.log (q.mass s / p.mass s) =
              q.mass s * (1 - (q.mass s / p.mass s)⁻¹) := by
          rw [hterm_eq]
          field_simp [hq, hpne]
        have hlog_eq :
            Real.log (q.mass s / p.mass s) = 1 - (q.mass s / p.mass s)⁻¹ := by
          exact mul_left_cancel₀ hq hmul_eq
        have hu_eq : q.mass s / p.mass s = 1 :=
          (RealLogOneSubInvLe (div_pos hqpos hppos)).2.mp hlog_eq
        exact (div_eq_one_iff_eq hpne).mp hu_eq
    · intro hmass
      unfold FiniteRelativeEntropy
      apply Finset.sum_eq_zero
      intro s _hs
      by_cases hq : q.mass s = 0
      · simp [hq]
      · have hpne : p.mass s ≠ 0 := by
          rw [← hmass s]
          exact hq
        simp [hq, (div_eq_one_iff_eq hpne).mpr (hmass s)]

end EntropyMethodsFormalization
