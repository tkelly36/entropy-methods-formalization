import Tablet.BregmanRowSupport

-- [TABLET NODE: BregmanSupportedPermutations]
noncomputable def BregmanSupportedPermutations {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ) : Finset (Equiv.Perm (Fin n)) :=
-- BODY
  by
    classical
    exact (Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ =>
      ∀ i : Fin n, σ i ∈ BregmanRowSupport A i
