import EntropyMethodsFormalization.AbsolutelyContinuous
import EntropyMethodsFormalization.FiniteMarginalAt
import EntropyMethodsFormalization.FinitePiProductLaw
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward

namespace EntropyMethodsFormalization

-- [TABLET NODE: FiniteJointAbsolutelyContinuousProduct]
theorem FiniteJointAbsolutelyContinuousProduct {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : FiniteProbabilityLaw ((i : ι) → Ω i)) :
    AbsolutelyContinuous p
      (FinitePiProductLaw (fun i => FiniteMarginalAt p i)) := by
-- BODY
  classical
  intro x hprod
  have hprod' : (Finset.univ : Finset ι).prod
      (fun i => (FiniteMarginalAt p i).mass (x i)) = 0 := by
    simpa [FinitePiProductLaw] using hprod
  rcases (Finset.prod_eq_zero_iff.mp hprod') with ⟨i, _hi_mem, hi_zero⟩
  have hsum_zero : ((Finset.univ : Finset ((i : ι) → Ω i)).filter
      (fun y => y i = x i)).sum p.mass = 0 := by
    simpa [FiniteMarginalAt, FinitePushforward] using hi_zero
  have hx_mem : x ∈ (Finset.univ : Finset ((i : ι) → Ω i)).filter
      (fun y => y i = x i) := by
    simp
  exact (Finset.sum_eq_zero_iff_of_nonneg
      (s := (Finset.univ : Finset ((i : ι) → Ω i)).filter
        (fun y => y i = x i))
      (f := p.mass)
      (fun y _hy => p.nonneg y)).mp hsum_zero x hx_mem

end EntropyMethodsFormalization
