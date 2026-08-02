import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import EntropyMethodsFormalization.LuriaBadEdgesThrough
import EntropyMethodsFormalization.LuriaExpectedLogAvailableCountBound

open MeasureTheory
open scoped intervalIntegral

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaExpectedLogAvailableCountIntegralBound]
theorem LuriaExpectedLogAvailableCountIntegralBound {V : Type*} [Fintype V]
    [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k d : ℕ)
    (hk : 2 ≤ k)
    (huniform : HypergraphKUniform H k)
    (hregular : HypergraphDRegular H d)
    (hmatching : HypergraphPerfectMatching H X)
    (available :
      LuriaAvailableEdges H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X}))
    (experiment :
      LuriaPriorityExperiment H
        (⟨X, hmatching⟩ :
          {X : Finset (Finset V) // HypergraphPerfectMatching H X})
        k d huniform hregular available) :
    ∀ v : V,
      (∫ t in (0 : ℝ)..1,
        experiment.conditionalExpectationGivenAlpha v t
          (fun ω => Real.log
            (available.availableCount (experiment.priority ω) v : ℝ))) ≤
        ∫ t in (0 : ℝ)..1,
          t ^ (k - 1) *
            Real.log
              (1 + ((LuriaBadEdgesThrough H
                (⟨X, hmatching⟩ :
                  {X : Finset (Finset V) // HypergraphPerfectMatching H X})
                v).card : ℝ) +
                (d : ℝ) * t ^ (k * (k - 1))) := by
-- BODY
  classical
  intro v
  let f : ℝ → ℝ := fun t =>
    experiment.conditionalExpectationGivenAlpha v t
      (fun ω => Real.log
        (available.availableCount (experiment.priority ω) v : ℝ))
  let g : ℝ → ℝ := fun t =>
    t ^ (k - 1) *
      Real.log
        (1 + ((LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          v).card : ℝ) +
          (d : ℝ) * t ^ (k * (k - 1)))
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ g t := by
    intro t ht
    exact LuriaExpectedLogAvailableCountBound H X k d hk huniform hregular hmatching
      available experiment v t ht.1 ht.2
  have harg_ge_one : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (1 : ℝ) ≤
        1 + ((LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          v).card : ℝ) +
          (d : ℝ) * t ^ (k * (k - 1)) := by
    intro t ht
    have hbad_nonneg : 0 ≤ ((LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          v).card : ℝ) := by positivity
    have hpow_nonneg : 0 ≤ t ^ (k * (k - 1)) := pow_nonneg ht.1 _
    have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
    nlinarith [mul_nonneg hd_nonneg hpow_nonneg]
  have hg_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g t := by
    intro t ht
    have ht_pow : 0 ≤ t ^ (k - 1) := pow_nonneg ht.1 _
    have hlog_nonneg : 0 ≤ Real.log
        (1 + ((LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          v).card : ℝ) +
          (d : ℝ) * t ^ (k * (k - 1))) :=
      Real.log_nonneg (harg_ge_one t ht)
    exact mul_nonneg ht_pow hlog_nonneg
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have hpow_cont : ContinuousOn (fun t : ℝ => t ^ (k - 1)) (Set.Icc (0 : ℝ) 1) :=
      continuousOn_id.pow _
    have hinner_cont : ContinuousOn
        (fun t : ℝ =>
          1 + ((LuriaBadEdgesThrough H
            (⟨X, hmatching⟩ :
              {X : Finset (Finset V) // HypergraphPerfectMatching H X})
            v).card : ℝ) +
            (d : ℝ) * t ^ (k * (k - 1))) (Set.Icc (0 : ℝ) 1) := by
      fun_prop
    have hinner_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        1 + ((LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X})
          v).card : ℝ) +
          (d : ℝ) * t ^ (k * (k - 1)) ≠ 0 := by
      intro t ht hzero
      have hone := harg_ge_one t ht
      linarith
    have hlog_cont : ContinuousOn
        (fun t : ℝ => Real.log
          (1 + ((LuriaBadEdgesThrough H
            (⟨X, hmatching⟩ :
              {X : Finset (Finset V) // HypergraphPerfectMatching H X})
            v).card : ℝ) +
            (d : ℝ) * t ^ (k * (k - 1)))) (Set.Icc (0 : ℝ) 1) :=
      hinner_cont.log hinner_ne
    exact hpow_cont.mul hlog_cont
  have hg_int : IntervalIntegrable g volume (0 : ℝ) 1 := by
    have hg_cont_u : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hg_cont
    exact hg_cont_u.intervalIntegrable
  by_cases hf_int : IntervalIntegrable f volume (0 : ℝ) 1
  · exact intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
      (by norm_num) hf_int hg_int hpoint
  · have hf_zero : (∫ t in (0 : ℝ)..1, f t) = 0 :=
      intervalIntegral.integral_undef hf_int
    have hg_nonneg_int : 0 ≤ ∫ t in (0 : ℝ)..1, g t :=
      intervalIntegral.integral_nonneg (by norm_num) hg_nonneg
    simpa [f, g, hf_zero] using hg_nonneg_int

end EntropyMethodsFormalization
