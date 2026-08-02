import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import EntropyMethodsFormalization.FiniteLogJensen

open MeasureTheory
open scoped intervalIntegral

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaVertexBadIntegralAggregation]
theorem LuriaVertexBadIntegralAggregation {V : Type*} [Fintype V]
    (k d C : ℕ) (b : V → ℕ)
    (hsum : (((Finset.univ : Finset V).sum fun v => b v : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) * (C : ℝ)) :
    ((Finset.univ : Finset V).sum fun v =>
      ∫ t in (0 : ℝ)..1,
        t ^ (k - 1) * Real.log (1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1)))) ≤
      (Fintype.card V : ℝ) *
        ∫ t in (0 : ℝ)..1,
          t ^ (k - 1) * Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)) := by
-- BODY
  classical
  by_cases hVzero : Fintype.card V = 0
  · haveI : IsEmpty V := Fintype.card_eq_zero_iff.mp hVzero
    simp
  have hVpos_nat : 0 < Fintype.card V := Nat.pos_of_ne_zero hVzero
  have hVpos : 0 < (Fintype.card V : ℝ) := by exact_mod_cast hVpos_nat
  let lhsFun : V → ℝ → ℝ := fun v t =>
    t ^ (k - 1) * Real.log (1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1)))
  let rhsFun : ℝ → ℝ := fun t =>
    (Fintype.card V : ℝ) *
      (t ^ (k - 1) * Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)))
  have hlhs_int : ∀ v : V, IntervalIntegrable (lhsFun v) volume (0 : ℝ) 1 := by
    intro v
    have hinner_cont : ContinuousOn
        (fun t : ℝ => 1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1)))
        (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have hinner_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1)) ≠ 0 := by
      intro t ht hzero
      have hpow_nonneg : 0 ≤ t ^ (k * (k - 1)) := pow_nonneg ht.1 _
      have hnonneg : 0 ≤ (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1)) := by
        exact add_nonneg (by positivity) (mul_nonneg (by positivity) hpow_nonneg)
      nlinarith
    have hlog_cont : ContinuousOn
        (fun t : ℝ =>
          Real.log (1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1))))
        (Set.Icc (0 : ℝ) 1) := hinner_cont.log hinner_ne
    have hcont : ContinuousOn (lhsFun v) (Set.Icc (0 : ℝ) 1) := by
      exact (continuousOn_id.pow _).mul hlog_cont
    have hcont_u : ContinuousOn (lhsFun v) (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont
    exact hcont_u.intervalIntegrable
  have hrhs_int0 : IntervalIntegrable rhsFun volume (0 : ℝ) 1 := by
    have hinner_cont : ContinuousOn
        (fun t : ℝ => 1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ))
        (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have hinner_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ) ≠ 0 := by
      intro t ht hzero
      have hpow_nonneg : 0 ≤ t ^ (k * (k - 1)) := pow_nonneg ht.1 _
      have hnonneg : 0 ≤ (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ) := by
        exact add_nonneg (mul_nonneg (by positivity) hpow_nonneg) (by positivity)
      nlinarith
    have hlog_cont : ContinuousOn
        (fun t : ℝ => Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)))
        (Set.Icc (0 : ℝ) 1) := hinner_cont.log hinner_ne
    have hbase_cont : ContinuousOn
        (fun t : ℝ =>
          t ^ (k - 1) *
            Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)))
        (Set.Icc (0 : ℝ) 1) := (continuousOn_id.pow _).mul hlog_cont
    have hcont : ContinuousOn rhsFun (Set.Icc (0 : ℝ) 1) := by
      exact continuousOn_const.mul hbase_cont
    have hcont_u : ContinuousOn rhsFun (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hcont
    exact hcont_u.intervalIntegrable
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (Finset.univ : Finset V).sum (fun v => lhsFun v t) ≤ rhsFun t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    let w : V → ℝ := fun _ => (Fintype.card V : ℝ)⁻¹
    let x : V → ℝ := fun v => 1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1))
    have hw_nonneg : ∀ v, 0 ≤ w v := by intro v; dsimp [w]; positivity
    have hw_sum : (Finset.univ : Finset V).sum w = 1 := by
      simp [w, hVpos.ne']
    have hx_pos : ∀ v, 0 < x v := by
      intro v
      dsimp [x]
      positivity
    have hJ := FiniteLogJensen w x hw_nonneg hw_sum hx_pos
    have hsumx_eq : (Finset.univ : Finset V).sum (fun i => w i * x i) =
        (Fintype.card V : ℝ)⁻¹ *
          ((Fintype.card V : ℝ) * (1 + (d : ℝ) * t ^ (k * (k - 1))) +
            (((Finset.univ : Finset V).sum fun v => b v : ℕ) : ℝ)) := by
      calc
        (Finset.univ : Finset V).sum (fun i => w i * x i)
            = (Fintype.card V : ℝ)⁻¹ *
              ((Finset.univ : Finset V).sum fun i => x i) := by
                simp [w, Finset.mul_sum]
        _ = (Fintype.card V : ℝ)⁻¹ *
              ((Fintype.card V : ℝ) * (1 + (d : ℝ) * t ^ (k * (k - 1))) +
                (((Finset.univ : Finset V).sum fun v => b v : ℕ) : ℝ)) := by
                congr 1
                simp [x, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
                  add_assoc, add_comm, add_left_comm, mul_add]
    have hsumx_le : (Finset.univ : Finset V).sum (fun i => w i * x i) ≤
        1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ) := by
      rw [hsumx_eq]
      calc
        (Fintype.card V : ℝ)⁻¹ *
            ((Fintype.card V : ℝ) * (1 + (d : ℝ) * t ^ (k * (k - 1))) +
              (((Finset.univ : Finset V).sum fun v => b v : ℕ) : ℝ))
            ≤ (Fintype.card V : ℝ)⁻¹ *
            ((Fintype.card V : ℝ) * (1 + (d : ℝ) * t ^ (k * (k - 1))) +
              (Fintype.card V : ℝ) * (C : ℝ)) := by
              gcongr
        _ = 1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ) := by
              field_simp [hVpos.ne']
    have hsumx_pos : 0 < (Finset.univ : Finset V).sum (fun i => w i * x i) := by
      rw [hsumx_eq]
      positivity
    have hlog_avg_le : Real.log ((Finset.univ : Finset V).sum (fun i => w i * x i)) ≤
        Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)) := by
      exact Real.log_le_log hsumx_pos hsumx_le
    have hsumlog_le :
        (Finset.univ : Finset V).sum (fun v => Real.log (x v)) ≤
          (Fintype.card V : ℝ) *
            Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)) := by
      have hJ' : (Finset.univ : Finset V).sum (fun i => w i * Real.log (x i)) ≤
          Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)) :=
        hJ.trans hlog_avg_le
      have hscale := mul_le_mul_of_nonneg_left hJ' (le_of_lt hVpos)
      convert hscale using 1
      simp [w, Finset.mul_sum, hVpos.ne']
    have htpow_nonneg : 0 ≤ t ^ (k - 1) := pow_nonneg ht0 _
    calc
      (Finset.univ : Finset V).sum (fun v => lhsFun v t)
          = t ^ (k - 1) * (Finset.univ : Finset V).sum (fun v => Real.log (x v)) := by
              simp [lhsFun, x, Finset.mul_sum]
      _ ≤ t ^ (k - 1) *
            ((Fintype.card V : ℝ) *
              Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ))) := by
              exact mul_le_mul_of_nonneg_left hsumlog_le htpow_nonneg
      _ = rhsFun t := by ring
  calc
    ((Finset.univ : Finset V).sum fun v =>
      ∫ t in (0 : ℝ)..1,
        t ^ (k - 1) * Real.log (1 + (b v : ℝ) + (d : ℝ) * t ^ (k * (k - 1))))
        = ∫ t in (0 : ℝ)..1, (Finset.univ : Finset V).sum (fun v => lhsFun v t) := by
          simpa [lhsFun] using
            (intervalIntegral.integral_finset_sum (μ := volume) (a := (0 : ℝ)) (b := 1)
              (s := (Finset.univ : Finset V)) (f := fun v t => lhsFun v t)
              (by intro v hv; exact hlhs_int v)).symm
    _ ≤ ∫ t in (0 : ℝ)..1, rhsFun t := by
          have hsum_int :
              IntervalIntegrable
                (fun t => (Finset.univ : Finset V).sum (fun v => lhsFun v t))
                volume (0 : ℝ) 1 := by
            have hfun :
                (fun t => (Finset.univ : Finset V).sum (fun v => lhsFun v t)) =
                  ((Finset.univ : Finset V).sum fun v => lhsFun v) := by
              funext t
              simp
            rw [hfun]
            exact IntervalIntegrable.sum (s := (Finset.univ : Finset V))
              (f := fun v => lhsFun v) (by intro v hv; exact hlhs_int v)
          exact intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
            hsum_int hrhs_int0 hpoint
    _ = (Fintype.card V : ℝ) *
        ∫ t in (0 : ℝ)..1,
          t ^ (k - 1) * Real.log (1 + (d : ℝ) * t ^ (k * (k - 1)) + (C : ℝ)) := by
          simp [rhsFun, intervalIntegral.integral_const_mul]

end EntropyMethodsFormalization
