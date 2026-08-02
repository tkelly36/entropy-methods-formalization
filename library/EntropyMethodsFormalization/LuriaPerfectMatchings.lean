import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphMaxCodegree
import EntropyMethodsFormalization.HypergraphPerfectMatchingCount
import EntropyMethodsFormalization.LuriaEntropyIntegralBound
import EntropyMethodsFormalization.LuriaIntegralLimit

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaPerfectMatchings]
theorem LuriaPerfectMatchings (k : ℕ) (hk : 2 ≤ k)
    {V : ℕ → Type*} [∀ m : ℕ, Fintype (V m)] [∀ m : ℕ, DecidableEq (V m)]
    (H : ∀ m : ℕ, FiniteHypergraph (V m)) (d Δ : ℕ → ℕ)
    (hnonempty : ∀ m : ℕ, 1 ≤ Fintype.card (V m))
    (huniform : ∀ m : ℕ, HypergraphKUniform (H m) k)
    (hregular : ∀ m : ℕ, HypergraphDRegular (H m) (d m))
    (hcodeg : ∀ m : ℕ, HypergraphMaxCodegree (H m) = Δ m)
    (hd : Filter.Tendsto (fun m : ℕ => (d m : ℝ)) Filter.atTop Filter.atTop)
    (hΔ : Filter.Tendsto (fun m : ℕ => (Δ m : ℝ) / (d m : ℝ))
      Filter.atTop (nhds 0)) :
    ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m in Filter.atTop,
        (HypergraphPerfectMatchingCount (H m) : ℝ) ≤
          Real.exp (((Fintype.card (V m) : ℝ) / (k : ℝ)) *
            (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε)) := by
-- BODY
  classical
  intro ε hε
  have hk_pos_nat : 0 < k := lt_of_lt_of_le (by norm_num : 0 < 2) hk
  have hk_pos_real : 0 < (k : ℝ) := by exact_mod_cast hk_pos_nat
  have hk_sub_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.one_le_of_lt hk_pos_nat)]
    norm_num
  let I : ℕ → ℝ :=
    fun m =>
      ∫ t in (0 : ℝ)..1,
        t ^ (k - 1) *
          Real.log
            (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
              (Nat.choose k 2 : ℝ) * (Δ m : ℝ))
  have hlim :
      Filter.Tendsto
        (fun m : ℕ => (k : ℝ) * I m - Real.log (d m : ℝ))
        Filter.atTop (nhds (-(k - 1 : ℝ))) := by
    simpa [I] using LuriaIntegralLimit k hk d Δ hd hΔ
  have heventual_integral :
      ∀ᶠ m in Filter.atTop,
        I m ≤
          (1 / (k : ℝ)) *
            (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε) := by
    have heventual :
        ∀ᶠ m in Filter.atTop,
          (k : ℝ) * I m - Real.log (d m : ℝ) <
            -(k - 1 : ℝ) + ε := by
      exact hlim.eventually_lt tendsto_const_nhds (by linarith)
    refine heventual.mono ?_
    intro m hm
    have hmul :
        (k : ℝ) * I m ≤
          Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε := by
      rw [← hk_sub_cast]
      linarith
    calc
      I m = (1 / (k : ℝ)) * ((k : ℝ) * I m) := by
              field_simp [ne_of_gt hk_pos_real]
      _ ≤ (1 / (k : ℝ)) *
            (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε) := by
              exact mul_le_mul_of_nonneg_left hmul (by positivity)
  refine heventual_integral.mono ?_
  intro m hm
  by_cases hMzero : HypergraphPerfectMatchingCount (H m) = 0
  · rw [hMzero, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · have hMpos : 0 < HypergraphPerfectMatchingCount (H m) :=
      Nat.pos_of_ne_zero hMzero
    have hlog_bound :=
      LuriaEntropyIntegralBound (H := H m) (k := k) (d := d m) (Δ := Δ m)
        hk (huniform m) (hregular m) (hcodeg m) hMpos
    have hn_nonneg : 0 ≤ (Fintype.card (V m) : ℝ) := by positivity
    have hscaled :
        Real.log (HypergraphPerfectMatchingCount (H m) : ℝ) ≤
          (Fintype.card (V m) : ℝ) *
            ((1 / (k : ℝ)) *
              (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε)) :=
      hlog_bound.trans (mul_le_mul_of_nonneg_left hm hn_nonneg)
    have htarget :
        Real.log (HypergraphPerfectMatchingCount (H m) : ℝ) ≤
          ((Fintype.card (V m) : ℝ) / (k : ℝ)) *
            (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε) := by
      simpa [I, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hscaled
    have hMpos_real : 0 < (HypergraphPerfectMatchingCount (H m) : ℝ) := by
      exact_mod_cast hMpos
    calc
      (HypergraphPerfectMatchingCount (H m) : ℝ)
          = Real.exp (Real.log (HypergraphPerfectMatchingCount (H m) : ℝ)) := by
              rw [Real.exp_log hMpos_real]
      _ ≤
          Real.exp (((Fintype.card (V m) : ℝ) / (k : ℝ)) *
            (Real.log (d m : ℝ) - ((k : ℝ) - 1) + ε)) :=
              Real.exp_le_exp.mpr htarget

end EntropyMethodsFormalization
