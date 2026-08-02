import EntropyMethodsFormalization.EntropySubadditivity
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteConditionalMutualIndependence
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: ConditionalEntropySubadditivity]
theorem ConditionalEntropySubadditivity {ι Y : Type*} [Fintype ι] [Fintype Y]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw (((i : ι) → Ω i) × Y)) :
    FiniteConditionalEntropy p ≤
      ((Finset.univ : Finset ι).sum fun i =>
        FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2)))) ∧
    (FiniteConditionalEntropy p =
      ((Finset.univ : Finset ι).sum fun i =>
        FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2)))) ↔
      FiniteConditionalMutualIndependence p) := by
-- BODY
  classical
  let a : Y → ℝ := fun y => (FiniteMarginalRight p).mass y
  let fiberLaw (y : Y) (hy : a y ≠ 0) : FiniteProbabilityLaw ((i : ι) → Ω i) :=
    { mass := fun x => FiniteConditionalMass p y x
      nonneg := by
        intro x
        have hay_nonneg : 0 ≤ a y := (FiniteMarginalRight p).nonneg y
        unfold FiniteConditionalMass a at *
        rw [if_neg hy]
        exact div_nonneg (p.nonneg (x, y)) hay_nonneg
      total := by
        have hmargin_eq_sum :
            a y = (Finset.univ : Finset ((i : ι) → Ω i)).sum
              (fun x => p.mass (x, y)) := by
          unfold a FiniteMarginalRight FinitePushforward
          simp only
          symm
          refine Finset.sum_bij (fun x _ => (x, y)) ?_ ?_ ?_ ?_
          · intro x hx
            simp
          · intro x₁ hx₁ x₂ hx₂ h
            simpa using congrArg Prod.fst h
          · intro z hz
            refine ⟨z.1, by simp, ?_⟩
            cases z with
            | mk x y' =>
                simp at hz ⊢
                exact hz.symm
          · intro x hx
            rfl
        unfold FiniteConditionalMass
        have hy' : (FiniteMarginalRight p).mass y ≠ 0 := by
          simpa [a] using hy
        simp only [if_neg hy']
        simp only [div_eq_mul_inv]
        rw [← Finset.sum_mul, ← hmargin_eq_sum]
        exact mul_inv_cancel₀ hy }
  have hfiber_subadd :
      ∀ (y : Y) (hy : a y ≠ 0),
        FiniteEntropy (fiberLaw y hy) ≤
          ((Finset.univ : Finset ι).sum fun i =>
            FiniteEntropy (FiniteMarginalAt (fiberLaw y hy) i)) ∧
        (FiniteEntropy (fiberLaw y hy) =
          ((Finset.univ : Finset ι).sum fun i =>
            FiniteEntropy (FiniteMarginalAt (fiberLaw y hy) i)) ↔
          FiniteMutualIndependence (fiberLaw y hy)) := by
    intro y hy
    exact EntropySubadditivity (fiberLaw y hy)
  have hzero_fiber :
      ∀ (y : Y), a y = 0 →
        (∀ x : (i : ι) → Ω i, FiniteConditionalMass p y x = 0) := by
    intro y hy x
    unfold FiniteConditionalMass
    simp [a] at hy
    rw [if_pos hy]
  have hcoord_fiber_eq :
      ∀ (y : Y) (hy : a y ≠ 0) (i : ι) (u : Ω i),
        (FiniteMarginalAt (fiberLaw y hy) i).mass u =
          FiniteConditionalMass (FinitePushforward p (fun z => (z.1 i, z.2))) y u := by
    intro y hy i u
    let q : FiniteProbabilityLaw (Ω i × Y) :=
      FinitePushforward p (fun z => (z.1 i, z.2))
    have hq_right : (FiniteMarginalRight q).mass y = a y := by
      unfold q a FiniteMarginalRight FinitePushforward
      simp only
      convert
        (Finset.sum_fiberwise_eq_sum_filter
          (Finset.univ : Finset (((i : ι) → Ω i) × Y))
          ((Finset.univ : Finset (Ω i × Y)).filter (fun z => z.2 = y))
          (fun z => (z.1 i, z.2))
          p.mass) using 1
      · apply Finset.sum_congr rfl
        intro x hx
        simp only [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro z hz
        by_cases h : (z.1 i, z.2) = x <;> simp [h]
      · simp
    have hq_mass : q.mass (u, y) =
        (((Finset.univ : Finset ((i : ι) → Ω i)).filter
          (fun x : (i : ι) → Ω i => x i = u)).sum
          (fun x => p.mass (x, y))) := by
      unfold q FinitePushforward
      simp only
      refine Finset.sum_bij (fun z _ => z.1) ?_ ?_ ?_ ?_
      · intro z hz
        cases z with
        | mk x y' =>
            simp at hz ⊢
            exact hz.1
      · intro z₁ hz₁ z₂ hz₂ h
        cases z₁ with
        | mk x₁ y₁ =>
        cases z₂ with
        | mk x₂ y₂ =>
            simp at hz₁ hz₂ h ⊢
            subst h
            exact ⟨rfl, by simpa using hz₁.2.trans hz₂.2.symm⟩
      · intro x hx
        refine ⟨(x, y), by simpa using hx, by simp⟩
      · intro z hz
        cases z with
        | mk x y' =>
            simp at hz ⊢
            rw [hz.2]
    change
      ((Finset.univ : Finset ((i : ι) → Ω i)).filter
        (fun x : (i : ι) → Ω i => x i = u)).sum (fiberLaw y hy).mass =
        FiniteConditionalMass q y u
    unfold FiniteConditionalMass
    rw [hq_right]
    rw [if_neg hy]
    rw [show q.mass (u, y) =
        (((Finset.univ : Finset ((i : ι) → Ω i)).filter
          (fun x : (i : ι) → Ω i => x i = u)).sum
          (fun x => p.mass (x, y))) from hq_mass]
    unfold fiberLaw
    simp only
    have hy' : (FiniteMarginalRight p).mass y ≠ 0 := by
      simpa [a] using hy
    simp only [FiniteConditionalMass, if_neg hy']
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul]
  have hfiber_independence :
      ∀ (y : Y) (hy : a y ≠ 0),
        FiniteMutualIndependence (fiberLaw y hy) ↔
          ∀ x : (i : ι) → Ω i,
            FiniteConditionalMass p y x =
              ((Finset.univ : Finset ι).prod fun i =>
                FiniteConditionalMass
                  (FinitePushforward p (fun z => (z.1 i, z.2))) y (x i)) := by
    intro y hy
    constructor
    · intro h x
      specialize h x
      simpa [FiniteMutualIndependence, FinitePiProductLaw, fiberLaw,
        hcoord_fiber_eq y hy] using h
    · intro h x
      specialize h x
      simpa [FiniteMutualIndependence, FinitePiProductLaw, fiberLaw,
        hcoord_fiber_eq y hy] using h
  have hpointwise_from_cond :
      FiniteConditionalMutualIndependence p →
        ∀ (y : Y) (hy : a y ≠ 0), FiniteMutualIndependence (fiberLaw y hy) := by
    intro hcond y hy
    exact (hfiber_independence y hy).2 (hcond y (by simpa [a] using hy))
  have hcond_from_pointwise :
      (∀ (y : Y) (hy : a y ≠ 0), FiniteMutualIndependence (fiberLaw y hy)) →
        FiniteConditionalMutualIndependence p := by
    intro hpt y hy
    exact (hfiber_independence y (by simpa [a] using hy)).1
      (hpt y (by simpa [a] using hy))
  let fiberEntropy : Y → ℝ := fun y =>
    if hy : a y = 0 then 0 else FiniteEntropy (fiberLaw y hy)
  let fiberCoordEntropy : Y → ι → ℝ := fun y i =>
    if hy : a y = 0 then 0 else
      FiniteEntropy (FiniteMarginalAt (fiberLaw y hy) i)
  have hfull :
      FiniteConditionalEntropy p =
        (Finset.univ : Finset Y).sum fun y => a y * fiberEntropy y := by
    unfold FiniteConditionalEntropy fiberEntropy FiniteEntropy
    apply Finset.sum_congr rfl
    intro y hy_mem
    by_cases hy0 : a y = 0
    · simp [hy0]
      left
      simpa [a] using hy0
    · simp only [dif_neg hy0]
      congr 1
      unfold fiberLaw FiniteConditionalMass
      have hy0' : (FiniteMarginalRight p).mass y ≠ 0 := by
        simpa [a] using hy0
      simp only [hy0', if_false]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases hcx : p.mass (x, y) / (FiniteMarginalRight p).mass y = 0
      · simp [hcx]
      · simp [hcx]
  have hcoord :
      ((Finset.univ : Finset ι).sum fun i =>
        FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2)))) =
        (Finset.univ : Finset Y).sum fun y =>
          a y * ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i) := by
    have hcoord_i :
        ∀ i : ι,
          FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2))) =
            (Finset.univ : Finset Y).sum fun y => a y * fiberCoordEntropy y i := by
      intro i
      let q : FiniteProbabilityLaw (Ω i × Y) :=
        FinitePushforward p (fun z => (z.1 i, z.2))
      unfold FiniteConditionalEntropy
      apply Finset.sum_congr rfl
      intro y hy_mem
      have hq_right : (FiniteMarginalRight q).mass y = a y := by
        unfold q a FiniteMarginalRight FinitePushforward
        simp only
        convert
          (Finset.sum_fiberwise_eq_sum_filter
            (Finset.univ : Finset (((i : ι) → Ω i) × Y))
            ((Finset.univ : Finset (Ω i × Y)).filter (fun z => z.2 = y))
            (fun z => (z.1 i, z.2))
            p.mass) using 1
        · apply Finset.sum_congr rfl
          intro x hx
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z hz
          by_cases h : (z.1 i, z.2) = x <;> simp [h]
        · simp
      unfold fiberCoordEntropy FiniteEntropy
      by_cases hy0 : a y = 0
      · simp [hy0]
        left
        rw [show (FiniteMarginalRight (FinitePushforward p (fun z => (z.1 i, z.2)))).mass y =
            a y by simpa [q] using hq_right]
        exact hy0
      · simp only [dif_neg hy0]
        rw [hq_right]
        congr 1
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro u hu
        rw [hcoord_fiber_eq y hy0 i u]
        by_cases hcu :
            FiniteConditionalMass (FinitePushforward p (fun z => (z.1 i, z.2))) y u = 0
        · simp [hcu]
        · simp [hcu]
    calc
      ((Finset.univ : Finset ι).sum fun i =>
        FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2))))
          = (Finset.univ : Finset ι).sum fun i =>
              (Finset.univ : Finset Y).sum fun y => a y * fiberCoordEntropy y i := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hcoord_i i
      _ = (Finset.univ : Finset Y).sum fun y =>
            (Finset.univ : Finset ι).sum fun i => a y * fiberCoordEntropy y i := by
            exact Finset.sum_comm
      _ = (Finset.univ : Finset Y).sum fun y =>
            a y * ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i) := by
            apply Finset.sum_congr rfl
            intro y hy
            rw [Finset.mul_sum]
  have hglobal_ineq :
      FiniteConditionalEntropy p ≤
        ((Finset.univ : Finset ι).sum fun i =>
          FiniteConditionalEntropy (FinitePushforward p (fun z => (z.1 i, z.2)))) := by
    rw [hfull, hcoord]
    apply Finset.sum_le_sum
    intro y hy_mem
    by_cases hy0 : a y = 0
    · simp [fiberEntropy, fiberCoordEntropy, hy0]
    · have hay_nonneg : 0 ≤ a y := (FiniteMarginalRight p).nonneg y
      apply mul_le_mul_of_nonneg_left ?_ hay_nonneg
      simpa [fiberEntropy, fiberCoordEntropy, hy0] using (hfiber_subadd y hy0).1
  constructor
  · exact hglobal_ineq
  · constructor
    · intro heq
      let fiberDefect : Y → ℝ := fun y =>
        ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i) - fiberEntropy y
      have hdef_nonneg : ∀ y : Y, 0 ≤ fiberDefect y := by
        intro y
        by_cases hy0 : a y = 0
        · simp [fiberDefect, fiberEntropy, fiberCoordEntropy, hy0]
        · have hsub := (hfiber_subadd y hy0).1
          simp [fiberDefect, fiberEntropy, fiberCoordEntropy, hy0]
          exact hsub
      have hexp :
          ((Finset.univ : Finset Y).sum fun y => a y * fiberEntropy y) =
            ((Finset.univ : Finset Y).sum fun y =>
              a y * ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i)) := by
        rw [← hfull, ← hcoord]
        exact heq
      have hweighted_zero :
          ((Finset.univ : Finset Y).sum fun y => a y * fiberDefect y) = 0 := by
        calc
          ((Finset.univ : Finset Y).sum fun y => a y * fiberDefect y)
              = ((Finset.univ : Finset Y).sum fun y =>
                  a y * ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i) -
                    a y * fiberEntropy y) := by
                apply Finset.sum_congr rfl
                intro z hz
                simp [fiberDefect]
                ring
          _ = ((Finset.univ : Finset Y).sum fun y =>
                a y * ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i)) -
              ((Finset.univ : Finset Y).sum fun y => a y * fiberEntropy y) := by
                rw [Finset.sum_sub_distrib]
          _ = 0 := by
                linarith
      apply hcond_from_pointwise
      intro y hy
      have hfiber_eq :
          FiniteEntropy (fiberLaw y hy) =
            ((Finset.univ : Finset ι).sum fun i =>
              FiniteEntropy (FiniteMarginalAt (fiberLaw y hy) i)) := by
        have hterm_nonneg :
            ∀ z ∈ (Finset.univ : Finset Y), 0 ≤ a z * fiberDefect z := by
          intro z hz
          exact mul_nonneg ((FiniteMarginalRight p).nonneg z) (hdef_nonneg z)
        have hy_mem : y ∈ (Finset.univ : Finset Y) := by simp
        have hle :
            a y * fiberDefect y ≤
              ((Finset.univ : Finset Y).sum fun z => a z * fiberDefect z) := by
          exact Finset.single_le_sum hterm_nonneg hy_mem
        have hterm_zero : a y * fiberDefect y = 0 := by
          have hnon : 0 ≤ a y * fiberDefect y := hterm_nonneg y hy_mem
          linarith
        have hay_pos : 0 < a y := by
          have hay_nonneg : 0 ≤ a y := (FiniteMarginalRight p).nonneg y
          exact lt_of_le_of_ne hay_nonneg (Ne.symm hy)
        have hdef_zero : fiberDefect y = 0 := by
          have hdef_y_nonneg : 0 ≤ fiberDefect y := hdef_nonneg y
          nlinarith
        have hfiber :
            fiberEntropy y =
              ((Finset.univ : Finset ι).sum fun i => fiberCoordEntropy y i) := by
          unfold fiberDefect at hdef_zero
          linarith
        simpa [fiberEntropy, fiberCoordEntropy, hy] using hfiber
      exact (hfiber_subadd y hy).2.mp hfiber_eq
    · intro hcond
      have hfiber_eq :
          ∀ (y : Y) (hy : a y ≠ 0),
            FiniteEntropy (fiberLaw y hy) =
              ((Finset.univ : Finset ι).sum fun i =>
                FiniteEntropy (FiniteMarginalAt (fiberLaw y hy) i)) := by
        intro y hy
        exact (hfiber_subadd y hy).2.mpr (hpointwise_from_cond hcond y hy)
      -- Average the pointwise equalities over the fibers and rewrite the
      -- coordinate fiber entropies using `hcoord_fiber_eq`.
      rw [hfull, hcoord]
      apply Finset.sum_congr rfl
      intro y hy_mem
      by_cases hy0 : a y = 0
      · simp [fiberEntropy, fiberCoordEntropy, hy0]
      · congr 1
        simpa [fiberEntropy, fiberCoordEntropy, hy0] using hfiber_eq y hy0

end EntropyMethodsFormalization
