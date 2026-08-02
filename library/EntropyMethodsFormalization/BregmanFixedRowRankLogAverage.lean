import EntropyMethodsFormalization.BregmanRankLogAverage
import EntropyMethodsFormalization.BregmanSupportedPermutations
import EntropyMethodsFormalization.UniformProbabilityLaw
import EntropyMethodsFormalization.UniformRelativeRank

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanFixedRowRankLogAverage]
lemma BregmanFixedRowRankLogAverage {n : ℕ}
    [Nonempty (Fin n ≃ Fin (Fintype.card (Fin n)))]
    (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ZeroOneMatrix A)
    (σ : Equiv.Perm (Fin n))
    (hσ : σ ∈ BregmanSupportedPermutations A)
    (i : Fin n) :
    ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
        (UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))).mass ρ *
          Real.log
            (((Finset.univ : Finset (Fin n)).filter fun j =>
              σ j ∈ BregmanRowSupport A i ∧ (ρ i).val ≤ (ρ j).val).card : ℝ)) =
      Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
        ((BregmanRowSupport A i).card : ℝ) := by
-- BODY
  classical
  have _h01 : ZeroOneMatrix A := h01
  let T : Finset (Fin n) :=
    (Finset.univ : Finset (Fin n)).filter fun j => σ j ∈ BregmanRowSupport A i
  have hiT : i ∈ T := by
    have hσ_support : ∀ r : Fin n, σ r ∈ BregmanRowSupport A r := by
      simpa [BregmanSupportedPermutations] using hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hσ_support i⟩
  have hT_card : T.card = (BregmanRowSupport A i).card := by
    let e : T ≃ (BregmanRowSupport A i) := {
      toFun := fun j => ⟨σ j.1, (Finset.mem_filter.mp j.2).2⟩
      invFun := fun a => ⟨σ.symm a.1, by
        dsimp [T]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [a.2]⟩⟩
      left_inv := by
        intro j
        apply Subtype.ext
        simp
      right_inv := by
        intro a
        apply Subtype.ext
        simp
    }
    simpa [Fintype.card_coe] using Fintype.card_congr e
  have huniform_rank_log_average :
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          (UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))).mass ρ *
            Real.log
              (Fintype.card {j : Fin n // j ∈ T ∧ (ρ i).val ≤ (ρ j).val} : ℝ)) =
        ((Finset.Icc 1 T.card).sum fun s => Real.log (s : ℝ)) / (T.card : ℝ) := by
    let Ω := Fin n ≃ Fin (Fintype.card (Fin n))
    let rank : Ω → ℕ := fun ρ =>
      Fintype.card {j : Fin n // j ∈ T ∧ (ρ i).val ≤ (ρ j).val}
    have hT_pos : 0 < T.card := Finset.card_pos.mpr ⟨i, hiT⟩
    have hcardΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Classical.choice inferInstance⟩
    have hrank_pos : ∀ ρ : Ω, 1 ≤ rank ρ := by
      intro ρ
      dsimp [rank]
      rw [Nat.succ_le_iff]
      exact Fintype.card_pos_iff.mpr ⟨⟨i, hiT, le_rfl⟩⟩
    have hrank_le : ∀ ρ : Ω, rank ρ ≤ T.card := by
      intro ρ
      dsimp [rank]
      calc
        Fintype.card {j : Fin n // j ∈ T ∧ (ρ i).val ≤ (ρ j).val}
            ≤ Fintype.card {j : Fin n // j ∈ T} :=
              Fintype.card_subtype_mono _ _ (by intro j hj; exact hj.1)
        _ = T.card := Fintype.card_coe T
    have hfiber :
        ∀ k : ℕ, k ∈ Finset.Icc 1 T.card →
          ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card * T.card =
            Fintype.card Ω := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ T.card := (Finset.mem_Icc.mp hk).2
      have h := UniformRelativeRank (T := T) (i := i) hiT k hk1 hk2
      have hcard :
          Fintype.card {ρ : Ω // rank ρ = k} =
            ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card := by
        exact Fintype.card_of_subtype
          ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k)
          (by intro ρ; simp)
      rw [← hcard]
      simpa [Ω, rank] using h
    have hsum_by_rank :
        ((Finset.univ : Finset Ω).sum fun ρ => Real.log (rank ρ : ℝ)) =
          (Finset.Icc 1 T.card).sum fun k =>
            (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) *
              Real.log (k : ℝ) := by
      calc
        ((Finset.univ : Finset Ω).sum fun ρ => Real.log (rank ρ : ℝ))
            =
          ((Finset.Icc 1 T.card).sum fun k =>
            ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).sum fun ρ =>
              Real.log (rank ρ : ℝ)) := by
              rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset Ω))
                (t := Finset.Icc 1 T.card) (g := rank)
                (f := fun ρ => Real.log (rank ρ : ℝ))]
              intro ρ _hρ
              exact Finset.mem_Icc.mpr ⟨hrank_pos ρ, hrank_le ρ⟩
        _ = (Finset.Icc 1 T.card).sum fun k =>
            (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) *
              Real.log (k : ℝ) := by
              apply Finset.sum_congr rfl
              intro k hk
              calc
                ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).sum
                    (fun ρ => Real.log (rank ρ : ℝ))
                    =
                  ((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).sum
                    (fun _ρ => Real.log (k : ℝ)) := by
                      apply Finset.sum_congr rfl
                      intro ρ hρ
                      have hρk : rank ρ = k := (Finset.mem_filter.mp hρ).2
                      rw [hρk]
                _ = (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) *
                      Real.log (k : ℝ) := by
                      simp [Finset.sum_const, nsmul_eq_mul]
    change ((Finset.univ : Finset Ω).sum fun ρ =>
          (Fintype.card Ω : ℝ)⁻¹ * Real.log (rank ρ : ℝ)) =
        ((Finset.Icc 1 T.card).sum fun s => Real.log (s : ℝ)) / (T.card : ℝ)
    rw [← Finset.mul_sum]
    rw [hsum_by_rank]
    have hfiber_cast :
        ∀ k ∈ Finset.Icc 1 T.card,
          (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) =
            (Fintype.card Ω : ℝ) / (T.card : ℝ) := by
      intro k hk
      have h := hfiber k hk
      have hcast :
          (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) *
            (T.card : ℝ) = (Fintype.card Ω : ℝ) := by
        exact_mod_cast h
      exact (eq_div_iff (by exact_mod_cast ne_of_gt hT_pos)).mpr hcast
    calc
      (Fintype.card Ω : ℝ)⁻¹ *
          ((Finset.Icc 1 T.card).sum fun k =>
            (((Finset.univ : Finset Ω).filter fun ρ => rank ρ = k).card : ℝ) *
              Real.log (k : ℝ))
          =
        (Fintype.card Ω : ℝ)⁻¹ *
          ((Finset.Icc 1 T.card).sum fun k =>
            ((Fintype.card Ω : ℝ) / (T.card : ℝ)) *
              Real.log (k : ℝ)) := by
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            rw [hfiber_cast k hk]
      _ = ((Finset.Icc 1 T.card).sum fun s => Real.log (s : ℝ)) / (T.card : ℝ) := by
            rw [← Finset.mul_sum]
            field_simp [ne_of_gt hcardΩ_pos,
              ne_of_gt (by exact_mod_cast hT_pos : (0 : ℝ) < T.card)]
  have hleft :
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
        (UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))).mass ρ *
          Real.log
            (((Finset.univ : Finset (Fin n)).filter fun j =>
              σ j ∈ BregmanRowSupport A i ∧ (ρ i).val ≤ (ρ j).val).card : ℝ)) =
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
        (UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))).mass ρ *
          Real.log
            (Fintype.card {j : Fin n // j ∈ T ∧ (ρ i).val ≤ (ρ j).val} : ℝ)) := by
    apply Finset.sum_congr rfl
    intro ρ _hρ
    congr 2
    exact_mod_cast (Fintype.card_of_subtype
      ((Finset.univ : Finset (Fin n)).filter fun j =>
        σ j ∈ BregmanRowSupport A i ∧ (ρ i).val ≤ (ρ j).val)
      (by
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · intro h
          exact ⟨h.1, by simpa using h.2⟩
        · intro h
          exact ⟨h.1, by simpa using h.2⟩)).symm
  calc
    ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
        (UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))).mass ρ *
          Real.log
            (((Finset.univ : Finset (Fin n)).filter fun j =>
              σ j ∈ BregmanRowSupport A i ∧ (ρ i).val ≤ (ρ j).val).card : ℝ))
        =
      ((Finset.Icc 1 T.card).sum fun s => Real.log (s : ℝ)) / (T.card : ℝ) := by
        rw [hleft]
        exact huniform_rank_log_average
    _ = Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
        ((BregmanRowSupport A i).card : ℝ) := by
        rw [hT_card]
        exact BregmanRankLogAverage (by
          rw [← hT_card]
          exact Finset.card_pos.mpr ⟨i, hiT⟩)

end EntropyMethodsFormalization
