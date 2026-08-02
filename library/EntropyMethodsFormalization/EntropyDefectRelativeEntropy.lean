import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteJointAbsolutelyContinuousProduct
import EntropyMethodsFormalization.FiniteMarginalAt
import EntropyMethodsFormalization.FinitePiProductLaw
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FiniteRelativeEntropy

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyDefectRelativeEntropy]
lemma EntropyDefectRelativeEntropy {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw ((i : ι) → Ω i)) :
    ((Finset.univ : Finset ι).sum fun i => FiniteEntropy (FiniteMarginalAt p i))
      - FiniteEntropy p =
        FiniteRelativeEntropy p
          (FinitePiProductLaw (fun i => FiniteMarginalAt p i))
          (FiniteJointAbsolutelyContinuousProduct p) := by
-- BODY
  classical
  let P : FiniteProbabilityLaw ((i : ι) → Ω i) :=
    FinitePiProductLaw (fun i => FiniteMarginalAt p i)
  have hPmass (x : (i : ι) → Ω i) :
      P.mass x = (Finset.univ : Finset ι).prod
        (fun i => (FiniteMarginalAt p i).mass (x i)) := by
    rfl
  have hP_ne_of_p_ne {x : (i : ι) → Ω i} (hx : p.mass x ≠ 0) :
      P.mass x ≠ 0 := by
    intro hPzero
    have hpzero := (FiniteJointAbsolutelyContinuousProduct p) x (by
      simpa [P] using hPzero)
    exact hx hpzero
  have hP_pos_of_p_ne {x : (i : ι) → Ω i} (hx : p.mass x ≠ 0) :
      0 < P.mass x :=
    lt_of_le_of_ne (P.nonneg x) (Ne.symm (hP_ne_of_p_ne hx))
  have hmarg_ne_of_p_ne {x : (i : ι) → Ω i} (hx : p.mass x ≠ 0) (i : ι) :
      (FiniteMarginalAt p i).mass (x i) ≠ 0 := by
    have hprod_ne :
        (Finset.univ : Finset ι).prod
            (fun j => (FiniteMarginalAt p j).mass (x j)) ≠ 0 := by
      simpa [hPmass x] using hP_ne_of_p_ne (x := x) hx
    exact (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hlog_prod {x : (i : ι) → Ω i} (hx : p.mass x ≠ 0) :
      Real.log (P.mass x) =
        (Finset.univ : Finset ι).sum
          (fun i => Real.log ((FiniteMarginalAt p i).mass (x i))) := by
    rw [hPmass x]
    exact Real.log_prod (fun i _hi => hmarg_ne_of_p_ne (x := x) hx i)
  have hrel_point (x : (i : ι) → Ω i) :
      (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x / P.mass x)) =
        (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x)) -
          p.mass x *
            (Finset.univ : Finset ι).sum
              (fun i => Real.log ((FiniteMarginalAt p i).mass (x i))) := by
    by_cases hx : p.mass x = 0
    · simp [hx]
    · have hpx_pos : 0 < p.mass x :=
        lt_of_le_of_ne (p.nonneg x) (Ne.symm hx)
      have hP_pos : 0 < P.mass x := hP_pos_of_p_ne (x := x) hx
      have hlog :
          Real.log (p.mass x / P.mass x) =
            Real.log (p.mass x) -
              (Finset.univ : Finset ι).sum
                (fun i => Real.log ((FiniteMarginalAt p i).mass (x i))) := by
        rw [Real.log_div hpx_pos.ne' hP_pos.ne', hlog_prod (x := x) hx]
      rw [if_neg hx, if_neg hx, hlog]
      ring
  have hrel_expand :
      FiniteRelativeEntropy p P (by simpa [P] using FiniteJointAbsolutelyContinuousProduct p) =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x))) -
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x *
            (Finset.univ : Finset ι).sum
              (fun i => Real.log ((FiniteMarginalAt p i).mass (x i)))) := by
    unfold FiniteRelativeEntropy
    calc
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun s => if p.mass s = 0 then 0 else p.mass s * Real.log (p.mass s / P.mass s)) =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x)) -
            p.mass x *
              (Finset.univ : Finset ι).sum
                (fun i => Real.log ((FiniteMarginalAt p i).mass (x i)))) := by
          apply Finset.sum_congr rfl
          intro x _hx
          exact hrel_point x
      _ =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x))) -
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x *
            (Finset.univ : Finset ι).sum
              (fun i => Real.log ((FiniteMarginalAt p i).mass (x i)))) := by
          rw [Finset.sum_sub_distrib]
  have hcoord_sum (i : ι) :
      (Finset.univ : Finset ((j : ι) → Ω j)).sum
          (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass (x i))) =
        (Finset.univ : Finset (Ω i)).sum
          (fun a => (FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a)) := by
    have hfiber :
        (Finset.univ : Finset ((j : ι) → Ω j)).sum
            (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass (x i))) =
          (Finset.univ : Finset (Ω i)).sum fun a =>
            ((Finset.univ : Finset ((j : ι) → Ω j)).filter
                (fun x => x i = a)).sum
              (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass (x i))) := by
      simpa using
        (Finset.sum_fiberwise_eq_sum_filter
          (Finset.univ : Finset ((j : ι) → Ω j))
          (Finset.univ : Finset (Ω i))
          (fun x : (j : ι) → Ω j => x i)
          (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass (x i)))).symm
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro a _ha
    calc
      ((Finset.univ : Finset ((j : ι) → Ω j)).filter
          (fun x => x i = a)).sum
        (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass (x i))) =
          ((Finset.univ : Finset ((j : ι) → Ω j)).filter
              (fun x => x i = a)).sum
            (fun x => p.mass x * Real.log ((FiniteMarginalAt p i).mass a)) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            rw [hx]
      _ =
          (((Finset.univ : Finset ((j : ι) → Ω j)).filter
              (fun x => x i = a)).sum p.mass) *
            Real.log ((FiniteMarginalAt p i).mass a) := by
            rw [Finset.sum_mul]
      _ =
          (FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a) := by
            simp [FiniteMarginalAt, FinitePushforward]
  have hcross :
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x *
            (Finset.univ : Finset ι).sum
              (fun i => Real.log ((FiniteMarginalAt p i).mass (x i)))) =
        (Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset (Ω i)).sum
            (fun a => (FiniteMarginalAt p i).mass a *
              Real.log ((FiniteMarginalAt p i).mass a)) := by
    calc
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x *
            (Finset.univ : Finset ι).sum
              (fun i => Real.log ((FiniteMarginalAt p i).mass (x i)))) =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (Finset.univ : Finset ι).sum
            (fun i => p.mass x *
              Real.log ((FiniteMarginalAt p i).mass (x i)))) := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [Finset.mul_sum]
      _ =
        (Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset ((j : ι) → Ω j)).sum
            (fun x => p.mass x *
              Real.log ((FiniteMarginalAt p i).mass (x i))) := by
          rw [Finset.sum_comm]
      _ =
        (Finset.univ : Finset ι).sum fun i =>
          (Finset.univ : Finset (Ω i)).sum
            (fun a => (FiniteMarginalAt p i).mass a *
              Real.log ((FiniteMarginalAt p i).mass a)) := by
          apply Finset.sum_congr rfl
          intro i _hi
          exact hcoord_sum i
  have hjoint_no_if :
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (if p.mass x = 0 then 0 else p.mass x * Real.log (p.mass x))) =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x * Real.log (p.mass x)) := by
    apply Finset.sum_congr rfl
    intro x _hx
    by_cases hx : p.mass x = 0
    · simp [hx]
    · simp [hx]
  have hmarg_no_if (i : ι) :
      (Finset.univ : Finset (Ω i)).sum
          (fun a => (if (FiniteMarginalAt p i).mass a = 0 then 0
            else (FiniteMarginalAt p i).mass a *
              Real.log ((FiniteMarginalAt p i).mass a))) =
        (Finset.univ : Finset (Ω i)).sum
          (fun a => (FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a)) := by
    apply Finset.sum_congr rfl
    intro a _ha
    by_cases ha : (FiniteMarginalAt p i).mass a = 0
    · simp [ha]
    · simp [ha]
  have hjoint_entropy_sum :
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => if p.mass x = 0 then 0 else
            -p.mass x * Real.log (p.mass x)) =
        -((Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x * Real.log (p.mass x))) := by
    calc
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => if p.mass x = 0 then 0 else
            -p.mass x * Real.log (p.mass x)) =
        (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => -(p.mass x * Real.log (p.mass x))) := by
          apply Finset.sum_congr rfl
          intro x _hx
          by_cases hx : p.mass x = 0
          · simp [hx]
          · simp [hx]
      _ =
        -((Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => p.mass x * Real.log (p.mass x))) := by
          rw [Finset.sum_neg_distrib]
  have hmarg_entropy_sum (i : ι) :
      (Finset.univ : Finset (Ω i)).sum
          (fun a => if (FiniteMarginalAt p i).mass a = 0 then 0 else
            -(FiniteMarginalAt p i).mass a *
              Real.log ((FiniteMarginalAt p i).mass a)) =
        -((Finset.univ : Finset (Ω i)).sum
          (fun a => (FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a))) := by
    calc
      (Finset.univ : Finset (Ω i)).sum
          (fun a => if (FiniteMarginalAt p i).mass a = 0 then 0 else
            -(FiniteMarginalAt p i).mass a *
              Real.log ((FiniteMarginalAt p i).mass a)) =
        (Finset.univ : Finset (Ω i)).sum
          (fun a => -((FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a))) := by
          apply Finset.sum_congr rfl
          intro a _ha
          by_cases ha : (FiniteMarginalAt p i).mass a = 0
          · simp [ha]
          · simp [ha]
      _ =
        -((Finset.univ : Finset (Ω i)).sum
          (fun a => (FiniteMarginalAt p i).mass a *
            Real.log ((FiniteMarginalAt p i).mass a))) := by
          rw [Finset.sum_neg_distrib]
  unfold FiniteEntropy
  rw [hrel_expand, hcross]
  rw [hjoint_entropy_sum]
  simp_rw [hmarg_entropy_sum]
  rw [hjoint_no_if]
  rw [Finset.sum_neg_distrib]
  ring

end EntropyMethodsFormalization
