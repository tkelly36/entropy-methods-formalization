import EntropyMethodsFormalization.BregmanSupportedPermutations
import EntropyMethodsFormalization.BregmanAvailableCardLeRelativeRank
import EntropyMethodsFormalization.BregmanFixedRowRankLogAverage
import EntropyMethodsFormalization.BregmanRankLogAverage
import EntropyMethodsFormalization.RandomisedChainRuleCoordinateSupports
import EntropyMethodsFormalization.UniformRelativeRank
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic

namespace EntropyMethodsFormalization

-- [TABLET NODE: BregmanPositiveEntropyBound]
lemma BregmanPositiveEntropyBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (h01 : ZeroOneMatrix A)
    (hpos : ∀ i : Fin n, 0 < (BregmanRowSupport A i).card)
    (hnonempty : (BregmanSupportedPermutations A).Nonempty) :
    Real.log ((BregmanSupportedPermutations A).card : ℝ) ≤
      (Finset.univ : Finset (Fin n)).sum fun i =>
        Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
          ((BregmanRowSupport A i).card : ℝ) := by
-- BODY
  classical
  have hlog_average :
      ∀ i : Fin n,
        ((Finset.Icc 1 (BregmanRowSupport A i).card).sum fun s =>
            Real.log (s : ℝ)) / ((BregmanRowSupport A i).card : ℝ) =
          Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
            ((BregmanRowSupport A i).card : ℝ) := by
    intro i
    exact BregmanRankLogAverage (hpos i)
  have havailable_rank_bridge :
      ∀ (σ : Equiv.Perm (Fin n)),
        σ ∈ BregmanSupportedPermutations A →
        ∀ (order : Fin n ≃ Fin n) (i : Fin n),
          i ∈ ((Finset.univ : Finset (Fin n)).filter fun j =>
              σ j ∈ BregmanRowSupport A i) ∧
            (((Finset.univ : Finset (Fin n)).filter fun a =>
              ∃ τ : Equiv.Perm (Fin n),
                τ ∈ BregmanSupportedPermutations A ∧
                (∀ j : Fin n,
                  (order j).val < (order i).val → τ j = σ j) ∧
                τ i = a).card) ≤
              (((Finset.univ : Finset (Fin n)).filter fun j =>
                σ j ∈ BregmanRowSupport A i ∧
                  (order i).val ≤ (order j).val).card) := by
    intro σ hσ order i
    exact BregmanAvailableCardLeRelativeRank A σ hσ order i
  let X : Finset (Fin n → Fin n) :=
    (BregmanSupportedPermutations A).image
      (fun σ : Equiv.Perm (Fin n) => fun i : Fin n => σ i)
  have hX_card :
      X.card = (BregmanSupportedPermutations A).card := by
    dsimp [X]
    exact Finset.card_image_iff.mpr (by
      intro σ _hσ τ _hτ hστ
      ext i
      exact congrArg Fin.val (congrFun hστ i))
  rcases hnonempty with ⟨σ0, hσ0⟩
  letI : Nonempty {x // x ∈ X} :=
    ⟨⟨(fun i : Fin n => σ0 i), by
      dsimp [X]
      exact Finset.mem_image.mpr ⟨σ0, hσ0, rfl⟩⟩⟩
  letI : Nonempty (Fin n ≃ Fin (Fintype.card (Fin n))) :=
    ⟨Fintype.equivFin (Fin n)⟩
  let orderLaw : FiniteProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n))) :=
    UniformProbabilityLaw (Fin n ≃ Fin (Fintype.card (Fin n)))
  let available :
      (Fin n ≃ Fin (Fintype.card (Fin n))) → (Fin n → Fin n) → Fin n → Finset (Fin n) :=
    fun ρ x i =>
      (Finset.univ : Finset (Fin n)).filter fun a =>
        ∃ y : Fin n → Fin n,
          y ∈ X ∧
          (∀ j : Fin n, (ρ j).val < (ρ i).val → y j = x j) ∧
          y i = a
  have hchain_bound :
      Real.log ((BregmanSupportedPermutations A).card : ℝ) ≤
        ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ X}).mass x *
            (Finset.univ : Finset (Fin n)).sum fun i =>
              Real.log ((available ρ x.1 i).card : ℝ))) := by
    have hraw := RandomisedChainRuleCoordinateSupports
      (X := X) (orderLaw := orderLaw) (order := fun ρ => ρ) (available := available)
      (by
        intro ρ x i a _hx
        simp [available])
    simpa [hX_card] using hraw
  have hfixed_row_average :
      ∀ (σ : Equiv.Perm (Fin n)),
        σ ∈ BregmanSupportedPermutations A →
        ∀ i : Fin n,
          ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
            orderLaw.mass ρ *
              Real.log
                (((Finset.univ : Finset (Fin n)).filter fun j =>
                  σ j ∈ BregmanRowSupport A i ∧
                    (ρ i).val ≤ (ρ j).val).card : ℝ)) =
            Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
              ((BregmanRowSupport A i).card : ℝ) := by
    intro σ hσ i
    simpa [orderLaw] using BregmanFixedRowRankLogAverage A h01 σ hσ i
  have hx_rep :
      ∀ x : {x // x ∈ X},
        ∃ σ : Equiv.Perm (Fin n),
          σ ∈ BregmanSupportedPermutations A ∧
            (fun i : Fin n => σ i) = x.1 := by
    intro x
    have hx : x.1 ∈ X := x.2
    dsimp [X] at hx
    rcases Finset.mem_image.mp hx with ⟨σ, hσ, hσx⟩
    exact ⟨σ, hσ, hσx⟩
  let σOf : {x // x ∈ X} → Equiv.Perm (Fin n) := fun x => Classical.choose (hx_rep x)
  have hσOf_mem : ∀ x : {x // x ∈ X}, σOf x ∈ BregmanSupportedPermutations A := by
    intro x
    exact (Classical.choose_spec (hx_rep x)).1
  have hσOf_eq : ∀ x : {x // x ∈ X}, (fun i : Fin n => σOf x i) = x.1 := by
    intro x
    exact (Classical.choose_spec (hx_rep x)).2
  have havailable_card_le :
      ∀ (ρ : Fin n ≃ Fin (Fintype.card (Fin n))) (x : {x // x ∈ X}) (i : Fin n),
        (available ρ x.1 i).card ≤
          (((Finset.univ : Finset (Fin n)).filter fun j =>
            σOf x j ∈ BregmanRowSupport A i ∧
              (ρ i).val ≤ (ρ j).val).card) := by
    intro ρ x i
    let availPerm : Finset (Fin n) :=
      (Finset.univ : Finset (Fin n)).filter fun a =>
        ∃ τ : Equiv.Perm (Fin n),
          τ ∈ BregmanSupportedPermutations A ∧
          (∀ j : Fin n, (ρ j).val < (ρ i).val → τ j = σOf x j) ∧
          τ i = a
    have hsubset : available ρ x.1 i ≤ availPerm := by
      intro a ha
      dsimp [available] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases ha with ⟨y, hyX, hprev, hyi⟩
      have hy_rep :
          ∃ τ : Equiv.Perm (Fin n),
            τ ∈ BregmanSupportedPermutations A ∧
              (fun i : Fin n => τ i) = y := by
        dsimp [X] at hyX
        rcases Finset.mem_image.mp hyX with ⟨τ, hτ, hτy⟩
        exact ⟨τ, hτ, hτy⟩
      rcases hy_rep with ⟨τ, hτ, hτy⟩
      dsimp [availPerm]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      refine ⟨τ, hτ, ?_, ?_⟩
      · intro j hj
        have hτj : τ j = y j := congrFun hτy j
        have hσj : σOf x j = x.1 j := congrFun (hσOf_eq x) j
        calc
          τ j = y j := hτj
          _ = x.1 j := hprev j hj
          _ = σOf x j := hσj.symm
      · calc
          τ i = y i := congrFun hτy i
          _ = a := hyi
    have hperm_le :
        availPerm.card ≤
          (((Finset.univ : Finset (Fin n)).filter fun j =>
            σOf x j ∈ BregmanRowSupport A i ∧
              (ρ i).val ≤ (ρ j).val).card) := by
      let late : Finset (Fin n) :=
        (Finset.univ : Finset (Fin n)).filter fun j =>
          σOf x j ∈ BregmanRowSupport A i ∧ (ρ i).val ≤ (ρ j).val
      have himage_subset : availPerm.image (σOf x).symm.toEmbedding ≤ late := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
        dsimp [availPerm] at ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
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
          have hlt : (ρ ((σOf x).symm a)).val < (ρ i).val := by
            omega
          have hprev_eq : τ ((σOf x).symm a) = σOf x ((σOf x).symm a) :=
            hprev ((σOf x).symm a) hlt
          have hτ_symm_eq_i : (σOf x).symm a = i := by
            apply τ.injective
            calc
              τ ((σOf x).symm a) = σOf x ((σOf x).symm a) := hprev_eq
              _ = a := by simp
              _ = τ i := hτi.symm
          rw [hτ_symm_eq_i] at hlt
          exact Nat.lt_irrefl _ hlt
      calc
        availPerm.card = (availPerm.image (σOf x).symm.toEmbedding).card := by
          exact (Finset.card_image_iff.mpr
            (fun a _ b _ h => (σOf x).symm.injective h)).symm
        _ ≤ late.card := Finset.card_le_card himage_subset
        _ =
          (((Finset.univ : Finset (Fin n)).filter fun j =>
            σOf x j ∈ BregmanRowSupport A i ∧
              (ρ i).val ≤ (ρ j).val).card) := rfl
    exact le_trans (Finset.card_le_card hsubset) hperm_le
  have hlog_available_le :
      ∀ (ρ : Fin n ≃ Fin (Fintype.card (Fin n))) (x : {x // x ∈ X}) (i : Fin n),
        Real.log ((available ρ x.1 i).card : ℝ) ≤
          Real.log
            (((Finset.univ : Finset (Fin n)).filter fun j =>
              σOf x j ∈ BregmanRowSupport A i ∧
                (ρ i).val ≤ (ρ j).val).card : ℝ) := by
    intro ρ x i
    have havail_pos : 0 < (available ρ x.1 i).card := by
      rw [Finset.card_pos]
      refine ⟨x.1 i, ?_⟩
      dsimp [available]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact ⟨x.1, x.2, by intro j _hj; rfl, rfl⟩
    exact Real.log_le_log (Nat.cast_pos.mpr havail_pos)
      (by exact_mod_cast havailable_card_le ρ x i)
  have hweighted_bound :
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ X}).mass x *
            (Finset.univ : Finset (Fin n)).sum fun i =>
              Real.log ((available ρ x.1 i).card : ℝ))) ≤
        ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ X}).mass x *
            (Finset.univ : Finset (Fin n)).sum fun i =>
              Real.log
                (((Finset.univ : Finset (Fin n)).filter fun j =>
                  σOf x j ∈ BregmanRowSupport A i ∧
                    (ρ i).val ≤ (ρ j).val).card : ℝ))) := by
    refine Finset.sum_le_sum ?_
    intro ρ _hρ
    refine mul_le_mul_of_nonneg_left ?_ (orderLaw.nonneg ρ)
    refine Finset.sum_le_sum ?_
    intro x _hx
    refine mul_le_mul_of_nonneg_left ?_ ((UniformProbabilityLaw {x // x ∈ X}).nonneg x)
    exact Finset.sum_le_sum (by
      intro i _hi
      exact hlog_available_le ρ x i)
  have hlate_sum_eq :
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ X}).mass x *
            (Finset.univ : Finset (Fin n)).sum fun i =>
              Real.log
                (((Finset.univ : Finset (Fin n)).filter fun j =>
                  σOf x j ∈ BregmanRowSupport A i ∧
                    (ρ i).val ≤ (ρ j).val).card : ℝ))) =
        (Finset.univ : Finset (Fin n)).sum fun i =>
          Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
            ((BregmanRowSupport A i).card : ℝ) := by
    calc
      ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ X}).mass x *
            (Finset.univ : Finset (Fin n)).sum fun i =>
              Real.log
                (((Finset.univ : Finset (Fin n)).filter fun j =>
                  σOf x j ∈ BregmanRowSupport A i ∧
                    (ρ i).val ≤ (ρ j).val).card : ℝ)))
          =
        ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
          (UniformProbabilityLaw {x // x ∈ X}).mass x *
          ((Finset.univ : Finset (Fin n)).sum fun i =>
            ((Finset.univ : Finset (Fin n ≃ Fin (Fintype.card (Fin n)))).sum fun ρ =>
              orderLaw.mass ρ *
                Real.log
                  (((Finset.univ : Finset (Fin n)).filter fun j =>
                    σOf x j ∈ BregmanRowSupport A i ∧
                      (ρ i).val ≤ (ρ j).val).card : ℝ)))) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _hx
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i _hi
            apply Finset.sum_congr rfl
            intro ρ _hρ
            ring
      _ =
        ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
          (UniformProbabilityLaw {x // x ∈ X}).mass x *
          ((Finset.univ : Finset (Fin n)).sum fun i =>
            Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
              ((BregmanRowSupport A i).card : ℝ))) := by
            apply Finset.sum_congr rfl
            intro x _hx
            congr 1
            apply Finset.sum_congr rfl
            intro i _hi
            exact hfixed_row_average (σOf x) (hσOf_mem x) i
      _ = (Finset.univ : Finset (Fin n)).sum fun i =>
          Real.log (Nat.factorial (BregmanRowSupport A i).card : ℝ) /
            ((BregmanRowSupport A i).card : ℝ) := by
            rw [← Finset.sum_mul]
            rw [(UniformProbabilityLaw {x // x ∈ X}).total]
            ring
  exact le_trans hchain_bound (le_trans hweighted_bound (le_of_eq hlate_sum_eq))

end EntropyMethodsFormalization
