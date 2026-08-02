import EntropyMethodsFormalization.HypergraphCodegree
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphMaxCodegree
import EntropyMethodsFormalization.HypergraphPerfectMatching
import EntropyMethodsFormalization.LuriaBadEdges
import EntropyMethodsFormalization.LuriaBadEdgesThrough

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaBadEdgeCount]
theorem LuriaBadEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (H : FiniteHypergraph V) (X : Finset (Finset V)) (k Δ : ℕ)
    (huniform : HypergraphKUniform H k)
    (hmatching : HypergraphPerfectMatching H X)
    (hcodeg : HypergraphMaxCodegree H = Δ) :
    ((LuriaBadEdges H
      (⟨X, hmatching⟩ :
        {X : Finset (Finset V) // HypergraphPerfectMatching H X})).card : ℝ) ≤
        ((Fintype.card V : ℝ) / (k : ℝ)) * ((Nat.choose k 2 : ℝ) * (Δ : ℝ)) ∧
      ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H
          (⟨X, hmatching⟩ :
            {X : Finset (Finset V) // HypergraphPerfectMatching H X}) v).card) ≤
        Fintype.card V * Nat.choose k 2 * Δ := by
-- BODY
  classical
  let Xsub : {X : Finset (Finset V) // HypergraphPerfectMatching H X} := ⟨X, hmatching⟩
  let bad : Finset (Finset V) := LuriaBadEdges H Xsub
  have hX_edges : X ⊆ H.edges := hmatching.1
  have hX_disj : (↑X : Set (Finset V)).PairwiseDisjoint (fun e => e) := by
    intro e he f hf hne
    exact hmatching.2.1 e he f hf hne
  have hXcard : Fintype.card V = X.card * k := by
    calc
      Fintype.card V = (X.biUnion id).card := by
        rw [hmatching.2.2, Finset.card_univ]
      _ = ∑ e ∈ X, e.card := by
        simpa [id] using (Finset.card_biUnion hX_disj)
      _ = ∑ e ∈ X, k := by
        refine Finset.sum_congr rfl ?_
        intro e he
        exact huniform e (hX_edges he)
      _ = X.card * k := by
        simp
  have hcodeg_le (u v : V) (huv : u ≠ v) : HypergraphCodegree H u v ≤ Δ := by
    have hp : (u, v) ∈
        ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2) := by
      simp [huv]
    have hle :
        HypergraphCodegree H u v ≤
          ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2).sup
            (fun p => HypergraphCodegree H p.1 p.2) := by
      simpa using
        (Finset.le_sup (s := ((Finset.univ : Finset (V × V)).filter fun p => p.1 ≠ p.2))
          (f := fun p => HypergraphCodegree H p.1 p.2) hp)
    have hle' : HypergraphCodegree H u v ≤ HypergraphMaxCodegree H := by
      simpa [HypergraphMaxCodegree] using hle
    simpa [hcodeg] using hle'
  have hpair_container_le (e s : Finset V) (hs : s ∈ e.powersetCard 2) :
      ((H.edges.filter fun f => s ⊆ f).card : ℕ) ≤ Δ := by
    rcases (Finset.mem_powersetCard.mp hs).2 with hs_card
    rcases (Finset.card_eq_two.mp hs_card) with ⟨u, v, huv, rfl⟩
    have hsubset_filter :
        (H.edges.filter fun f => ({u, v} : Finset V) ⊆ f) ⊆
          (H.edges.filter fun f => u ∈ f ∧ v ∈ f) := by
      intro f hf
      rcases Finset.mem_filter.mp hf with ⟨hfE, hsub⟩
      exact Finset.mem_filter.mpr ⟨hfE, by
        constructor
        · exact hsub (by simp)
        · exact hsub (by simp)⟩
    exact le_trans (Finset.card_le_card hsubset_filter) (hcodeg_le u v huv)
  have hbad_subset :
      bad ⊆ X.biUnion
        (fun e => (e.powersetCard 2).biUnion fun s =>
          H.edges.filter fun f => s ⊆ f) := by
    intro f hf
    have hf' : f ∈ H.edges ∧ ∃ e ∈ X, 1 < (f ∩ e).card := by
      simpa [bad, Xsub, LuriaBadEdges] using hf
    rcases hf' with ⟨hfE, e, heX, hcard⟩
    rcases Finset.one_lt_card.mp hcard with ⟨u, hu, v, hv, huv⟩
    let s : Finset V := {u, v}
    have hs_card : s.card = 2 := by
      simp [s, huv]
    have hs_sub_e : s ⊆ e := by
      intro w hw
      simp [s] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_inter.mp hu).2
      · exact (Finset.mem_inter.mp hv).2
    have hs_sub_f : s ⊆ f := by
      intro w hw
      simp [s] at hw
      rcases hw with rfl | rfl
      · exact (Finset.mem_inter.mp hu).1
      · exact (Finset.mem_inter.mp hv).1
    refine Finset.mem_biUnion.mpr ⟨e, heX, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨s, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨hs_sub_e, hs_card⟩
    · exact Finset.mem_filter.mpr ⟨hfE, hs_sub_f⟩
  have hbad_nat : bad.card ≤ X.card * Nat.choose k 2 * Δ := by
    calc
      bad.card ≤
          (X.biUnion
            (fun e => (e.powersetCard 2).biUnion fun s =>
              H.edges.filter fun f => s ⊆ f)).card :=
        Finset.card_le_card hbad_subset
      _ ≤ ∑ e ∈ X,
          ((e.powersetCard 2).biUnion fun s =>
            H.edges.filter fun f => s ⊆ f).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ e ∈ X, ∑ s ∈ e.powersetCard 2, (H.edges.filter fun f => s ⊆ f).card := by
        exact Finset.sum_le_sum (by
          intro e he
          exact Finset.card_biUnion_le)
      _ ≤ ∑ e ∈ X, ∑ s ∈ e.powersetCard 2, Δ := by
        refine Finset.sum_le_sum ?_
        intro e he
        exact Finset.sum_le_sum (by
          intro s hs
          exact hpair_container_le e s hs)
      _ = ∑ e ∈ X, (e.powersetCard 2).card * Δ := by
        simp
      _ = ∑ e ∈ X, Nat.choose k 2 * Δ := by
        refine Finset.sum_congr rfl ?_
        intro e he
        rw [Finset.card_powersetCard, huniform e (hX_edges he)]
      _ = X.card * Nat.choose k 2 * Δ := by
        simp [Nat.mul_assoc]
  have hthrough_eq :
      ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H Xsub v).card) =
        ∑ f ∈ bad, f.card := by
    calc
      ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H Xsub v).card)
          = ∑ v ∈ (Finset.univ : Finset V), (bad.filter fun f => v ∈ f).card := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            simp [bad, Xsub, LuriaBadEdgesThrough]
      _ = ∑ v ∈ (Finset.univ : Finset V), ∑ f ∈ bad, if v ∈ f then 1 else 0 := by
            refine Finset.sum_congr rfl ?_
            intro v hv
            rw [Finset.card_filter]
      _ = ∑ f ∈ bad, ∑ v ∈ (Finset.univ : Finset V), if v ∈ f then 1 else 0 := by
            rw [Finset.sum_comm]
      _ = ∑ f ∈ bad, f.card := by
            refine Finset.sum_congr rfl ?_
            intro f hf
            rw [Finset.sum_boole]
            simp
  have hthrough_le_bad : ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H Xsub v).card) ≤ bad.card * k := by
    rw [hthrough_eq]
    calc
      ∑ f ∈ bad, f.card ≤ ∑ f ∈ bad, k := by
        refine Finset.sum_le_sum ?_
        intro f hf
        have hfE : f ∈ H.edges := by
          have hf' : f ∈ H.edges ∧ ∃ e ∈ X, 1 < (f ∩ e).card := by
            simpa [bad, Xsub, LuriaBadEdges] using hf
          exact hf'.1
        exact le_of_eq (huniform f hfE)
      _ = bad.card * k := by
        simp
  have hsecond : ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H Xsub v).card) ≤
        Fintype.card V * Nat.choose k 2 * Δ := by
    calc
      ((Finset.univ : Finset V).sum fun v =>
        (LuriaBadEdgesThrough H Xsub v).card) ≤ bad.card * k := hthrough_le_bad
      _ ≤ (X.card * Nat.choose k 2 * Δ) * k := Nat.mul_le_mul_right k hbad_nat
      _ = Fintype.card V * Nat.choose k 2 * Δ := by
        calc
          (X.card * Nat.choose k 2 * Δ) * k =
              (X.card * k) * Nat.choose k 2 * Δ := by
            ring
          _ = Fintype.card V * Nat.choose k 2 * Δ := by
            rw [← hXcard]
  refine ⟨?_, hsecond⟩
  by_cases hk : k = 0
  · have hn : Fintype.card V = 0 := by
      simpa [hk] using hXcard
    have hbad_zero : bad.card = 0 := by
      apply Nat.eq_zero_of_le_zero
      simpa [hk] using hbad_nat
    simp [bad, Xsub, hk, hn, hbad_zero]
  · have hXreal : (X.card : ℝ) = (Fintype.card V : ℝ) / (k : ℝ) := by
      calc
        (X.card : ℝ) = ((X.card : ℝ) * (k : ℝ)) / (k : ℝ) := by
          rw [mul_div_cancel_right₀]
          exact_mod_cast hk
        _ = (Fintype.card V : ℝ) / (k : ℝ) := by
          rw [← Nat.cast_mul, ← hXcard]
    have hbad_real : (bad.card : ℝ) ≤
        (X.card : ℝ) * ((Nat.choose k 2 : ℝ) * (Δ : ℝ)) := by
      have hbad_nat' : bad.card ≤ X.card * (Nat.choose k 2 * Δ) := by
        simpa [Nat.mul_assoc] using hbad_nat
      exact_mod_cast hbad_nat'
    calc
      (((LuriaBadEdges H Xsub).card : ℝ)) = (bad.card : ℝ) := by
        rfl
      _ ≤ (X.card : ℝ) * ((Nat.choose k 2 : ℝ) * (Δ : ℝ)) := hbad_real
      _ = ((Fintype.card V : ℝ) / (k : ℝ)) *
          ((Nat.choose k 2 : ℝ) * (Δ : ℝ)) := by
        rw [hXreal]

end EntropyMethodsFormalization
