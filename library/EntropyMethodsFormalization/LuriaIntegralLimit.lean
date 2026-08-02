import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.MeanInequalitiesPow
import EntropyMethodsFormalization.Preamble

open MeasureTheory Set
open scoped Topology Interval

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaIntegralLimit]
theorem LuriaIntegralLimit (k : ℕ) (hk : 2 ≤ k) (d Δ : ℕ → ℕ)
    (hd : Filter.Tendsto (fun m : ℕ => (d m : ℝ)) Filter.atTop Filter.atTop)
    (hΔ : Filter.Tendsto (fun m : ℕ => (Δ m : ℝ) / (d m : ℝ))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun m : ℕ =>
        k *
          (∫ t in (0 : ℝ)..1,
            t ^ (k - 1) *
              Real.log
                (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
                  (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) -
          Real.log (d m : ℝ))
      Filter.atTop (nhds (-(k - 1 : ℝ))) := by
-- BODY
  have hk_one_lt : 1 < k := by
    exact lt_of_lt_of_le (by norm_num : 1 < 2) hk
  have hk_pos : 0 < k := lt_trans (by norm_num : 0 < 1) hk_one_lt
  have hk_minus_pos : 0 < k - 1 := Nat.sub_pos_of_lt hk_one_lt
  have hd_pos_real : ∀ᶠ m in Filter.atTop, 0 < (d m : ℝ) := by
    exact hd.eventually (Filter.eventually_gt_atTop (0 : ℝ))
  have hd_pos_nat : ∀ᶠ m in Filter.atTop, 0 < d m := by
    refine hd_pos_real.mono ?_
    intro m hm
    exact_mod_cast hm
  let eta : ℕ → ℝ :=
    fun m => (1 + (Nat.choose k 2 : ℝ) * (Δ m : ℝ)) / (d m : ℝ)
  have h_inv_d :
      Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (d m : ℝ))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hd
  have h_scaled_delta :
      Filter.Tendsto
        (fun m : ℕ => (Nat.choose k 2 : ℝ) * ((Δ m : ℝ) / (d m : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (Nat.choose k 2 : ℝ))).mul hΔ
  have h_eta :
      Filter.Tendsto eta Filter.atTop (nhds 0) := by
    have hsum :
        Filter.Tendsto
          (fun m : ℕ =>
            (1 : ℝ) / (d m : ℝ) +
              (Nat.choose k 2 : ℝ) * ((Δ m : ℝ) / (d m : ℝ)))
          Filter.atTop (nhds (0 + 0)) := h_inv_d.add h_scaled_delta
    have h_eventual_eq :
        eta =ᶠ[Filter.atTop]
          fun m : ℕ =>
            (1 : ℝ) / (d m : ℝ) +
              (Nat.choose k 2 : ℝ) * ((Δ m : ℝ) / (d m : ℝ)) := by
      refine hd_pos_real.mono ?_
      intro m hdm
      dsimp [eta]
      field_simp [ne_of_gt hdm]
    simpa using hsum.congr' h_eventual_eq.symm
  have h_eta_nonneg : ∀ m, 0 ≤ eta m := by
    intro m
    dsimp [eta]
    positivity
  let gamma : ℝ := (((k - 1 : ℕ) : ℝ))⁻¹
  let delta : ℕ → ℝ := fun m => eta m ^ gamma
  have hk_minus_pos_real : 0 < ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hk_minus_pos
  have h_gamma_pos : 0 < gamma := by
    dsimp [gamma]
    positivity
  have h_delta :
      Filter.Tendsto delta Filter.atTop (nhds 0) := by
    have hpow :
        Filter.Tendsto (fun x : ℝ => x ^ gamma) (nhds 0) (nhds (0 ^ gamma)) :=
      (Real.continuous_rpow_const (le_of_lt h_gamma_pos)).tendsto 0
    have hcomp := hpow.comp h_eta
    have hzero : (0 : ℝ) ^ gamma = 0 :=
      Real.zero_rpow h_gamma_pos.ne'
    simpa [delta, Function.comp_def, hzero] using hcomp
  have h_delta_nonneg : ∀ m, 0 ≤ delta m := by
    intro m
    dsimp [delta]
    exact Real.rpow_nonneg (h_eta_nonneg m) _
  have h_delta_mul_log :
      Filter.Tendsto (fun m : ℕ => delta m * Real.log (delta m))
        Filter.atTop (nhds 0) := by
    have hcont :
        Filter.Tendsto (fun x : ℝ => x * Real.log x) (nhds 0) (nhds 0) := by
      simpa using (Real.continuous_mul_log.tendsto (0 : ℝ))
    exact hcont.comp h_delta
  have h_one_add_delta_mul_log :
      Filter.Tendsto
        (fun m : ℕ => (1 + delta m) * Real.log (1 + delta m))
        Filter.atTop (nhds 0) := by
    have h_arg :
        Filter.Tendsto (fun m : ℕ => 1 + delta m) Filter.atTop (nhds (1 + 0)) :=
      (tendsto_const_nhds.add h_delta)
    have hcont :
        Filter.Tendsto (fun x : ℝ => x * Real.log x) (nhds 1) (nhds 0) := by
      simpa using (Real.continuous_mul_log.tendsto (1 : ℝ))
    simpa using hcont.comp (by simpa using h_arg)
  have h_upper_endpoint :
      Filter.Tendsto
        (fun m : ℕ =>
          ((k - 1 : ℕ) : ℝ) *
            ((1 + delta m) * Real.log (1 + delta m) -
              delta m * Real.log (delta m) - 1))
        Filter.atTop (nhds (-((k - 1 : ℕ) : ℝ))) := by
    have h_inner :
        Filter.Tendsto
          (fun m : ℕ =>
            (1 + delta m) * Real.log (1 + delta m) -
              delta m * Real.log (delta m) - 1)
          Filter.atTop (nhds (0 - 0 - 1)) :=
      (h_one_add_delta_mul_log.sub h_delta_mul_log).sub tendsto_const_nhds
    have h_scaled :=
      (tendsto_const_nhds (x := ((k - 1 : ℕ) : ℝ))).mul h_inner
    simpa [mul_neg, sub_eq_add_neg] using h_scaled
  have h_integral_log_unit :
      (∫ u in (0 : ℝ)..1, Real.log u) = -1 := by
    simp [integral_log]
  have h_lower_endpoint :
      ((k - 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, Real.log u) =
        -((k - 1 : ℕ) : ℝ) := by
    simp [h_integral_log_unit]
  have h_eta_pos : ∀ᶠ m in Filter.atTop, 0 < eta m := by
    refine hd_pos_real.mono ?_
    intro m hdm
    dsimp [eta]
    positivity
  have h_delta_pos : ∀ᶠ m in Filter.atTop, 0 < delta m := by
    refine h_eta_pos.mono ?_
    intro m hηm
    dsimp [delta]
    exact Real.rpow_pos_of_pos hηm gamma
  have h_delta_pow : ∀ m, delta m ^ (k - 1) = eta m := by
    intro m
    have h :=
      Real.rpow_inv_natCast_pow (x := eta m) (n := k - 1)
        (h_eta_nonneg m) (Nat.ne_of_gt hk_minus_pos)
    simpa [delta, gamma] using h
  let middle : ℕ → ℝ :=
    fun m => ∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1) + eta m)
  have h_original_eq_middle :
      (fun m : ℕ =>
        k *
          (∫ t in (0 : ℝ)..1,
            t ^ (k - 1) *
              Real.log
                (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
                  (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) -
          Real.log (d m : ℝ)) =ᶠ[Filter.atTop] middle := by
    filter_upwards [hd_pos_real, h_eta_pos] with m hdm hηm
    have hk_nat_pos : 0 < k := hk_pos
    have hk_pos_real : 0 < (k : ℝ) := by exact_mod_cast hk_nat_pos
    have h_subst :
        k *
          (∫ t in (0 : ℝ)..1,
            t ^ (k - 1) *
              Real.log
                (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
                  (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) =
        ∫ u in (0 : ℝ)..1,
          Real.log
            (1 + (d m : ℝ) * u ^ (k - 1) +
              (Nat.choose k 2 : ℝ) * (Δ m : ℝ)) := by
      have hsubst :=
        intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
          (a := (0 : ℝ)) (b := 1)
          (f := fun t : ℝ => t ^ k)
          (f' := fun t : ℝ => (k : ℝ) * t ^ (k - 1))
          (g := fun u : ℝ =>
            Real.log
              (1 + (d m : ℝ) * u ^ (k - 1) +
                (Nat.choose k 2 : ℝ) * (Δ m : ℝ)))
          (by fun_prop)
          (by
            intro x hx
            simpa using (hasDerivAt_pow (n := k) x))
          (by
            intro x hx
            exact mul_nonneg (le_of_lt hk_pos_real)
              (pow_nonneg (le_of_lt (by simpa using hx.1)) _))
      calc
        k *
            (∫ t in (0 : ℝ)..1,
              t ^ (k - 1) *
                Real.log
                  (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
                    (Nat.choose k 2 : ℝ) * (Δ m : ℝ)))
            = ∫ t in (0 : ℝ)..1,
                Real.log
                  (1 + (d m : ℝ) * (t ^ k) ^ (k - 1) +
                    (Nat.choose k 2 : ℝ) * (Δ m : ℝ)) *
                  ((k : ℝ) * t ^ (k - 1)) := by
              rw [← intervalIntegral.integral_const_mul]
              congr 1
              ext t
              rw [pow_mul]
              ring
        _ = ∫ u in (0 : ℝ)..1,
              Real.log
                (1 + (d m : ℝ) * u ^ (k - 1) +
                  (Nat.choose k 2 : ℝ) * (Δ m : ℝ)) := by
              simpa [Function.comp_apply, zero_pow (Nat.ne_of_gt hk_nat_pos), one_pow]
                using hsubst
    have h_factor :
        (∫ u in (0 : ℝ)..1,
          Real.log
            (1 + (d m : ℝ) * u ^ (k - 1) +
              (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) -
          Real.log (d m : ℝ) =
        ∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1) + eta m) := by
      have hBint :
          IntervalIntegrable (fun u : ℝ => Real.log (u ^ (k - 1) + eta m))
            volume (0 : ℝ) 1 := by
        have hcont_arg :
            ContinuousOn (fun u : ℝ => u ^ (k - 1) + eta m) (Icc (0 : ℝ) 1) := by
          fun_prop
        have hne : ∀ x ∈ Icc (0 : ℝ) 1, x ^ (k - 1) + eta m ≠ 0 := by
          intro x hx
          exact ne_of_gt (add_pos_of_nonneg_of_pos (pow_nonneg hx.1 _) hηm)
        exact (hcont_arg.log hne).intervalIntegrable_of_Icc (by norm_num)
      have hcongr :
          (∫ u in (0 : ℝ)..1,
            Real.log
              (1 + (d m : ℝ) * u ^ (k - 1) +
                (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) =
          ∫ u in (0 : ℝ)..1,
            (Real.log (d m : ℝ) + Real.log (u ^ (k - 1) + eta m)) := by
        refine intervalIntegral.integral_congr_ae (μ := volume) ?_
        filter_upwards with u hu
        have huIoc : u ∈ Ioc (0 : ℝ) 1 := by
          simpa [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hu
        have hu_nonneg : 0 ≤ u := le_of_lt huIoc.1
        have hinside_pos : 0 < u ^ (k - 1) + eta m :=
          add_pos_of_nonneg_of_pos (pow_nonneg hu_nonneg _) hηm
        have hfactor :
            1 + (d m : ℝ) * u ^ (k - 1) +
                (Nat.choose k 2 : ℝ) * (Δ m : ℝ) =
              (d m : ℝ) * (u ^ (k - 1) + eta m) := by
          dsimp [eta]
          field_simp [ne_of_gt hdm]
          ring
        rw [hfactor, Real.log_mul (ne_of_gt hdm) (ne_of_gt hinside_pos)]
      rw [hcongr]
      rw [intervalIntegral.integral_add]
      · simp
      · exact intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1)
      · exact hBint
    dsimp [middle]
    rw [h_subst, h_factor]
  have h_log_pow_integral :
      (∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1))) =
        ((k - 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, Real.log u) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (μ := volume) ?_
    filter_upwards with u hu
    rw [Real.log_pow]
  have h_lower_bound :
      ∀ᶠ m in Filter.atTop, -((k - 1 : ℕ) : ℝ) ≤ middle m := by
    refine h_eta_pos.mono ?_
    intro m hηm
    have hlog_int : IntervalIntegrable (fun u : ℝ => Real.log u) volume (0 : ℝ) 1 := by
      exact intervalIntegral.intervalIntegrable_of_integral_ne_zero (by simp [h_integral_log_unit])
    have hf :
        IntervalIntegrable (fun u : ℝ => Real.log (u ^ (k - 1))) volume (0 : ℝ) 1 := by
      have hlog :
          IntervalIntegrable (fun u : ℝ => ((k - 1 : ℕ) : ℝ) * Real.log u)
            volume (0 : ℝ) 1 := by
        exact hlog_int.const_mul _
      refine hlog.congr ?_
      intro u hu
      change ((k - 1 : ℕ) : ℝ) * Real.log u = Real.log (u ^ (k - 1))
      rw [Real.log_pow]
    have hg :
        IntervalIntegrable (fun u : ℝ => Real.log (u ^ (k - 1) + eta m))
          volume (0 : ℝ) 1 := by
      have hcont_arg :
          ContinuousOn (fun u : ℝ => u ^ (k - 1) + eta m) (Icc (0 : ℝ) 1) := by
        fun_prop
      have hne : ∀ x ∈ Icc (0 : ℝ) 1, x ^ (k - 1) + eta m ≠ 0 := by
        intro x hx
        exact ne_of_gt (add_pos_of_nonneg_of_pos (pow_nonneg hx.1 _) hηm)
      exact (hcont_arg.log hne).intervalIntegrable_of_Icc (by norm_num)
    have hmono :
        (∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1))) ≤
          ∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1) + eta m) := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
        (a := (0 : ℝ)) (b := 1)
        (f := fun u : ℝ => Real.log (u ^ (k - 1)))
        (g := fun u : ℝ => Real.log (u ^ (k - 1) + eta m))
        (by norm_num) hf hg ?_
      intro u hu
      have hbasepos : 0 < u ^ (k - 1) := by exact pow_pos hu.1 _
      exact Real.log_le_log hbasepos (by linarith)
    dsimp [middle]
    rw [← h_lower_endpoint, ← h_log_pow_integral]
    exact hmono
  have h_upper_bound :
      ∀ᶠ m in Filter.atTop,
        middle m ≤
          ((k - 1 : ℕ) : ℝ) *
            ((1 + delta m) * Real.log (1 + delta m) -
              delta m * Real.log (delta m) - 1) := by
    refine (h_eta_pos.and h_delta_pos).mono ?_
    intro m hm
    rcases hm with ⟨hηm, hδm⟩
    have hg1 :
        IntervalIntegrable (fun u : ℝ => Real.log (u ^ (k - 1) + eta m))
          volume (0 : ℝ) 1 := by
      have hcont_arg :
          ContinuousOn (fun u : ℝ => u ^ (k - 1) + eta m) (Icc (0 : ℝ) 1) := by
        fun_prop
      have hne : ∀ x ∈ Icc (0 : ℝ) 1, x ^ (k - 1) + eta m ≠ 0 := by
        intro x hx
        exact ne_of_gt (add_pos_of_nonneg_of_pos (pow_nonneg hx.1 _) hηm)
      exact (hcont_arg.log hne).intervalIntegrable_of_Icc (by norm_num)
    have hg2 :
        IntervalIntegrable
          (fun u : ℝ => ((k - 1 : ℕ) : ℝ) * Real.log (u + delta m))
          volume (0 : ℝ) 1 := by
      have hcont :
          ContinuousOn
            (fun u : ℝ => ((k - 1 : ℕ) : ℝ) * Real.log (u + delta m))
            (Icc (0 : ℝ) 1) := by
        have hcont_arg : ContinuousOn (fun u : ℝ => u + delta m) (Icc (0 : ℝ) 1) := by
          fun_prop
        have hne : ∀ x ∈ Icc (0 : ℝ) 1, x + delta m ≠ 0 := by
          intro x hx
          exact ne_of_gt (add_pos_of_nonneg_of_pos hx.1 hδm)
        exact ContinuousOn.const_mul (hcont_arg.log hne) _
      exact hcont.intervalIntegrable_of_Icc (by norm_num)
    have hmono :
        (∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1) + eta m)) ≤
          ((k - 1 : ℕ) : ℝ) *
            ∫ u in (0 : ℝ)..1, Real.log (u + delta m) := by
      have hmono' :
          (∫ u in (0 : ℝ)..1, Real.log (u ^ (k - 1) + eta m)) ≤
            ∫ u in (0 : ℝ)..1,
              ((k - 1 : ℕ) : ℝ) * Real.log (u + delta m) := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo (μ := volume)
          (a := (0 : ℝ)) (b := 1)
          (f := fun u : ℝ => Real.log (u ^ (k - 1) + eta m))
          (g := fun u : ℝ => ((k - 1 : ℕ) : ℝ) * Real.log (u + delta m))
          (by norm_num) hg1 hg2 ?_
        intro u hu
        have hu_nonneg : 0 ≤ u := le_of_lt hu.1
        have huδ_pos : 0 < u + delta m := add_pos hu.1 hδm
        have hpow_le : u ^ (k - 1) + eta m ≤ (u + delta m) ^ (k - 1) := by
          rw [← h_delta_pow m]
          have hp : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast hk_minus_pos
          have hr :=
            Real.add_rpow_le_rpow_add hu_nonneg (le_of_lt hδm) hp
          simpa [Real.rpow_natCast] using hr
        have hleftpos : 0 < u ^ (k - 1) + eta m :=
          add_pos_of_nonneg_of_pos (pow_nonneg hu_nonneg _) hηm
        have hlog := Real.log_le_log hleftpos hpow_le
        have hpowlog :
            Real.log ((u + delta m) ^ (k - 1)) =
              ((k - 1 : ℕ) : ℝ) * Real.log (u + delta m) := by
          rw [Real.log_pow]
        simpa [hpowlog] using hlog
      simpa only [intervalIntegral.integral_const_mul] using hmono'
    have hshift :
        ((k - 1 : ℕ) : ℝ) * (∫ u in (0 : ℝ)..1, Real.log (u + delta m)) =
          ((k - 1 : ℕ) : ℝ) *
            ((1 + delta m) * Real.log (1 + delta m) -
              delta m * Real.log (delta m) - 1) := by
      congr 1
      rw [intervalIntegral.integral_comp_add_right]
      rw [integral_log]
      ring_nf
    dsimp [middle]
    exact hmono.trans_eq hshift
  have h_middle :
      Filter.Tendsto middle Filter.atTop (nhds (-((k - 1 : ℕ) : ℝ))) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (tendsto_const_nhds (x := -((k - 1 : ℕ) : ℝ)))
      h_upper_endpoint h_lower_bound h_upper_bound
  have h_target_nat :
      Filter.Tendsto
        (fun m : ℕ =>
          k *
            (∫ t in (0 : ℝ)..1,
              t ^ (k - 1) *
                Real.log
                  (1 + (d m : ℝ) * t ^ (k * (k - 1)) +
                    (Nat.choose k 2 : ℝ) * (Δ m : ℝ))) -
            Real.log (d m : ℝ))
        Filter.atTop (nhds (-((k - 1 : ℕ) : ℝ))) := by
    exact h_middle.congr' h_original_eq_middle.symm
  simpa [Nat.cast_sub hk_one_lt.le] using h_target_nat

end EntropyMethodsFormalization
