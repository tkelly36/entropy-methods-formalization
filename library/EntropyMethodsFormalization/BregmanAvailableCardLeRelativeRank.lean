import EntropyMethodsFormalization.BregmanSupportedPermutations
import Mathlib.Data.Finset.Card

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanAvailableCardLeRelativeRank]
lemma BregmanAvailableCardLeRelativeRank {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℕ)
    (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ BregmanSupportedPermutations A)
    (order : Fin n ≃ Fin n) (i : Fin n) :
    i ∈ ((Finset.univ : Finset (Fin n)).filter fun j =>
        σ j ∈ BregmanRowSupport A i) ∧
      (((Finset.univ : Finset (Fin n)).filter fun a =>
        ∃ τ : Equiv.Perm (Fin n),
          τ ∈ BregmanSupportedPermutations A ∧
          (∀ j : Fin n, (order j).val < (order i).val → τ j = σ j) ∧
          τ i = a).card) ≤
        (((Finset.univ : Finset (Fin n)).filter fun j =>
          σ j ∈ BregmanRowSupport A i ∧
            (order i).val ≤ (order j).val).card) := by
-- BODY
  classical
  have hσ_support : ∀ r : Fin n, σ r ∈ BregmanRowSupport A r := by
    simpa [BregmanSupportedPermutations] using hσ
  have hi_mem :
      i ∈ ((Finset.univ : Finset (Fin n)).filter fun j =>
        σ j ∈ BregmanRowSupport A i) := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσ_support i⟩
  refine ⟨hi_mem, ?_⟩
  let avail : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun a =>
      ∃ τ : Equiv.Perm (Fin n),
        τ ∈ BregmanSupportedPermutations A ∧
        (∀ j : Fin n, (order j).val < (order i).val → τ j = σ j) ∧
        τ i = a
  let late : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j =>
      σ j ∈ BregmanRowSupport A i ∧ (order i).val ≤ (order j).val
  change avail.card ≤ late.card
  have himage_subset : avail.image σ.symm.toEmbedding ≤ late := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    dsimp [avail] at ha
    simp at ha
    rcases ha with ⟨τ, hτ, hprev, hτi⟩
    have hτ_support : ∀ r : Fin n, τ r ∈ BregmanRowSupport A r := by
      simpa [BregmanSupportedPermutations] using hτ
    have ha_support : a ∈ BregmanRowSupport A i := by
      rw [← hτi]
      exact hτ_support i
    dsimp [late]
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    refine ⟨?_, ?_⟩
    · simpa using ha_support
    · by_contra hnot
      have hlt : (order (σ.symm a)).val < (order i).val := by
        omega
      have hprev_eq : τ (σ.symm a) = σ (σ.symm a) := hprev (σ.symm a) hlt
      have hτ_symm_eq_i : σ.symm a = i := by
        apply τ.injective
        calc
          τ (σ.symm a) = σ (σ.symm a) := hprev_eq
          _ = a := by simp
          _ = τ i := hτi.symm
      rw [hτ_symm_eq_i] at hlt
      exact Nat.lt_irrefl _ hlt
  calc
    avail.card = (avail.image σ.symm.toEmbedding).card := by
      exact (Finset.card_image_iff.mpr
        (fun a _ b _ h => σ.symm.injective h)).symm
    _ ≤ late.card := Finset.card_le_card himage_subset

end EntropyMethodsFormalization
