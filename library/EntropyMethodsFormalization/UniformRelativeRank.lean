import EntropyMethodsFormalization.FiniteProbabilityLaw
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

namespace EntropyMethodsFormalization

-- [TABLET NODE: UniformRelativeRank]
lemma UniformRelativeRank {I : Type*} [Fintype I] [DecidableEq I]
    [Fintype (I ≃ Fin (Fintype.card I))]
    (T : Finset I) (i : I) (hi : i ∈ T) :
    ∀ k : ℕ, 1 ≤ k → k ≤ T.card →
      Fintype.card {ρ : I ≃ Fin (Fintype.card I) //
        Fintype.card {j : I // j ∈ T ∧ (ρ i).val ≤ (ρ j).val} = k} * T.card =
        Fintype.card (I ≃ Fin (Fintype.card I)) := by
-- BODY
  classical
  intro k hk_pos hk_le
  let rank (ρ : I ≃ Fin (Fintype.card I)) : ℕ :=
    Fintype.card {j : I // j ∈ T ∧ (ρ i).val ≤ (ρ j).val}
  have hT_pos : 0 < T.card := by
    exact Finset.card_pos.mpr ⟨i, hi⟩
  have rank_pos : ∀ ρ : I ≃ Fin (Fintype.card I), 1 ≤ rank ρ := by
    intro ρ
    dsimp [rank]
    rw [Nat.succ_le_iff]
    exact Fintype.card_pos_iff.mpr ⟨⟨i, hi, le_rfl⟩⟩
  have rank_le_T : ∀ ρ : I ≃ Fin (Fintype.card I), rank ρ ≤ T.card := by
    intro ρ
    dsimp [rank]
    calc
      Fintype.card {j : I // j ∈ T ∧ (ρ i).val ≤ (ρ j).val}
          ≤ Fintype.card {j : I // j ∈ T} := by
            exact Fintype.card_subtype_mono
              (fun j : I => j ∈ T ∧ (ρ i).val ≤ (ρ j).val)
              (fun j : I => j ∈ T)
              (by intro j hj; exact hj.1)
      _ = T.card := by
            exact Fintype.card_coe T
  let swapOrder (a : {j : I // j ∈ T}) (ρ : I ≃ Fin (Fintype.card I)) :
      I ≃ Fin (Fintype.card I) :=
    (Equiv.swap i a.1).trans ρ
  have swapOrder_apply (a : {j : I // j ∈ T}) (ρ : I ≃ Fin (Fintype.card I))
      (j : I) : swapOrder a ρ j = ρ ((Equiv.swap i a.1) j) := rfl
  have tailRank_exists_unique (ρ : I ≃ Fin (Fintype.card I)) :
      ∃! a : {j : I // j ∈ T},
        Fintype.card {b : {j : I // j ∈ T} // (ρ a.1).val ≤ (ρ b.1).val} = k := by
    let f : {j : I // j ∈ T} ↪ Fin (Fintype.card I) := {
      toFun a := ρ a.1
      inj' := by
        intro a b hab
        apply Subtype.ext
        exact ρ.injective hab }
    letI : LinearOrder {j : I // j ∈ T} := LinearOrder.lift' f f.injective
    have hsubtype_card : Fintype.card {j : I // j ∈ T} = T.card := by
      exact Fintype.card_coe T
    have hk_le_subtype : k ≤ Fintype.card {j : I // j ∈ T} := by
      simpa [hsubtype_card] using hk_le
    have hcard_pos : 0 < Fintype.card {j : I // j ∈ T} := lt_of_lt_of_le hk_pos hk_le_subtype
    let e : Fin (Fintype.card {j : I // j ∈ T}) ≃o {j : I // j ∈ T} :=
      Fintype.orderIsoFinOfCardEq {j : I // j ∈ T} rfl
    let m : Fin (Fintype.card {j : I // j ∈ T}) :=
      ⟨Fintype.card {j : I // j ∈ T} - k, Nat.sub_lt hcard_pos hk_pos⟩
    refine ⟨e m, ?_, ?_⟩
    · have hset :
          {b : {j : I // j ∈ T} // (f (e m)).val ≤ (f b).val} ≃
            Set.Ici (e.symm (e m)) := by
        refine
          { toFun := fun b => ⟨e.symm b.1, ?_⟩
            invFun := fun c => ⟨e c.1, ?_⟩
            left_inv := ?_
            right_inv := ?_ }
        · have hb : e m ≤ b.1 := b.2
          have hb' : e m ≤ e (e.symm b.1) := by simpa using hb
          simpa using (e.le_iff_le).mp hb'
        · have hc : m ≤ c.1 := by simpa using c.2
          exact (e.le_iff_le).mpr hc
        · intro b
          simp
        · intro c
          simp
      change Fintype.card {b : {j : I // j ∈ T} // (f (e m)).val ≤ (f b).val} = k
      rw [Fintype.card_congr hset]
      have : e.symm (e m) = m := by simp [e]
      rw [this]
      change Fintype.card (Set.Ici m) = k
      rw [Fintype.card_Ici]
      simp [m, hsubtype_card, Nat.sub_sub_self hk_le]
    · intro a ha
      have hset :
          {b : {j : I // j ∈ T} // (f a).val ≤ (f b).val} ≃ Set.Ici (e.symm a) := by
        refine
          { toFun := fun b => ⟨e.symm b.1, ?_⟩
            invFun := fun c => ⟨e c.1, ?_⟩
            left_inv := ?_
            right_inv := ?_ }
        · have hb : a ≤ b.1 := b.2
          have hb' : e (e.symm a) ≤ e (e.symm b.1) := by simpa using hb
          simpa using (e.le_iff_le).mp hb'
        · have hc : e.symm a ≤ c.1 := c.2
          change a ≤ e c.1
          simpa using (e.le_iff_le).mpr hc
        · intro b
          simp
        · intro c
          simp
      have htail : Fintype.card (Set.Ici (e.symm a)) = k := by
        rw [← Fintype.card_congr hset]
        exact ha
      rw [Fintype.card_Ici] at htail
      simp at htail
      have hidx : e.symm a = m := by
        apply Fin.ext
        dsimp [m]
        omega
      apply e.symm.injective
      simp [hidx]
  have this_fiber :
      Fintype.card {ρ : I ≃ Fin (Fintype.card I) // rank ρ = k} * T.card =
        Fintype.card (I ≃ Fin (Fintype.card I)) := by
    have swap_mem_T (a b : {j : I // j ∈ T}) :
        (Equiv.swap i a.1 b.1) ∈ T := by
      by_cases hbi : b.1 = i
      · simp [hbi, a.2]
      · by_cases hba : b.1 = a.1
        · simp [hba, hi]
        · simp [Equiv.swap_apply_def, hbi, hba, b.2]
    have swapOrder_rank (ρ : I ≃ Fin (Fintype.card I)) (a : {j : I // j ∈ T}) :
        rank (swapOrder a ρ) =
          Fintype.card {b : {j : I // j ∈ T} // (ρ a.1).val ≤ (ρ b.1).val} := by
      dsimp [rank]
      refine Fintype.card_congr ?_
      refine
        { toFun := fun b =>
            ⟨⟨(Equiv.swap i a.1) b.1, swap_mem_T a ⟨b.1, b.2.1⟩⟩, ?_⟩
          invFun := fun b =>
            ⟨(Equiv.swap i a.1) b.1.1, swap_mem_T a b.1, ?_⟩
          left_inv := ?_
          right_inv := ?_ }
      · simpa [swapOrder, Equiv.swap_apply_def] using b.2.2
      · have hswap_i : (Equiv.swap i a.1) i = a.1 := by simp
        have hswap_b :
            (Equiv.swap i a.1) ((Equiv.swap i a.1) b.1.1) = b.1.1 := by
          simp
        simpa [swapOrder, hswap_i, hswap_b] using b.2
      · intro b
        apply Subtype.ext
        simp
      · intro b
        apply Subtype.ext
        apply Subtype.ext
        simp
    let chosen (ρ : I ≃ Fin (Fintype.card I)) : {j : I // j ∈ T} :=
      Classical.choose (tailRank_exists_unique ρ)
    have chosen_spec (ρ : I ≃ Fin (Fintype.card I)) :
        Fintype.card {b : {j : I // j ∈ T} // (ρ (chosen ρ).1).val ≤ (ρ b.1).val} = k :=
      (Classical.choose_spec (tailRank_exists_unique ρ)).1
    have chosen_unique (ρ : I ≃ Fin (Fintype.card I))
        (a : {j : I // j ∈ T})
        (ha : Fintype.card {b : {j : I // j ∈ T} // (ρ a.1).val ≤ (ρ b.1).val} = k) :
        a = chosen ρ := by
      exact (Classical.choose_spec (tailRank_exists_unique ρ)).2 a ha
    let e :
        (I ≃ Fin (Fintype.card I)) ≃
          ({σ : I ≃ Fin (Fintype.card I) // rank σ = k} × {a : I // a ∈ T}) :=
      {
      toFun ρ :=
        (⟨swapOrder (chosen ρ) ρ, by
            rw [swapOrder_rank]
            exact chosen_spec ρ⟩,
          chosen ρ)
      invFun p := swapOrder p.2 p.1.1
      left_inv := by
        intro ρ
        dsimp
        apply Equiv.ext
        intro x
        simp [swapOrder]
      right_inv := by
        intro p
        rcases p with ⟨σ, a⟩
        dsimp
        have htail :
            Fintype.card
              {b : {j : I // j ∈ T} // ((swapOrder a σ.1) a.1).val ≤ ((swapOrder a σ.1) b.1).val} = k := by
          have hdouble : swapOrder a (swapOrder a σ.1) = σ.1 := by
            ext x
            simp [swapOrder]
          rw [← swapOrder_rank]
          simpa [hdouble] using σ.2
        have ha_chosen : chosen (swapOrder a σ.1) = a :=
          (chosen_unique (swapOrder a σ.1) a htail).symm
        ext x <;> simp [swapOrder, ha_chosen]
      }
    calc
      Fintype.card {ρ : I ≃ Fin (Fintype.card I) // rank ρ = k} * T.card
          = Fintype.card ({σ : I ≃ Fin (Fintype.card I) // rank σ = k} × {a : I // a ∈ T}) := by
            rw [Fintype.card_prod, Fintype.card_coe T]
      _ = Fintype.card (I ≃ Fin (Fintype.card I)) := by
            rw [Fintype.card_congr e]
  simpa [rank] using this_fiber

end EntropyMethodsFormalization
