import EntropyMethodsFormalization.FiniteProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: FinitePiProductLaw]
noncomputable def FinitePiProductLaw {ι : Type*} [Fintype ι]
    {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    [Fintype ((i : ι) → Ω i)]
    (p : ∀ i, FiniteProbabilityLaw (Ω i)) :
    FiniteProbabilityLaw ((i : ι) → Ω i) where
-- BODY
  mass x := (Finset.univ : Finset ι).prod fun i => (p i).mass (x i)
  nonneg x := by
    exact Finset.prod_nonneg (fun i _ => (p i).nonneg (x i))
  total := by
    classical
    have h_univ :
        (Finset.univ : Finset ((i : ι) → Ω i)) =
          Fintype.piFinset (fun i : ι => (Finset.univ : Finset (Ω i))) := by
      ext x
      simp
    calc
      (Finset.univ : Finset ((i : ι) → Ω i)).sum
          (fun x => (Finset.univ : Finset ι).prod fun i => (p i).mass (x i))
          =
          (Fintype.piFinset fun i : ι => (Finset.univ : Finset (Ω i))).sum
            (fun x => (Finset.univ : Finset ι).prod fun i => (p i).mass (x i)) := by
            rw [h_univ]
      _ = (Finset.univ : Finset ι).prod
          (fun i => (Finset.univ : Finset (Ω i)).sum fun y => (p i).mass y) := by
            rw [Finset.prod_univ_sum]
      _ = 1 := by
            simp [FiniteProbabilityLaw.total]

end EntropyMethodsFormalization
