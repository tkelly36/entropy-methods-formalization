import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.SpecialFunctions.Exp
import EntropyMethodsFormalization.BernoulliLaw
import EntropyMethodsFormalization.BinaryEntropy
import EntropyMethodsFormalization.BinaryEntropyBernoulli
import EntropyMethodsFormalization.BinaryEntropyMonotoneHalf
import EntropyMethodsFormalization.ConditionalEntropyRangeBound
import EntropyMethodsFormalization.EntropyDeterministicMap
import EntropyMethodsFormalization.EntropyRangeBound
import EntropyMethodsFormalization.EntropySubadditivity
import EntropyMethodsFormalization.EntropyRelativeUniform
import EntropyMethodsFormalization.FiniteMarginalAt
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FiniteRelativeEntropy

namespace EntropyMethodsFormalization

-- [TABLET NODE: BinaryEntropyBinomialTail]
theorem BinaryEntropyBinomialTail (n r : ℕ) (hn : 1 ≤ n) (hr : 2 * r ≤ n) :
    ((Finset.range (r + 1)).sum fun j => (Nat.choose n j : ℝ)) ≤
      Real.exp ((n : ℝ) * BinaryEntropy ((r : ℝ) / (n : ℝ))) := by
-- BODY
  classical
  let A : Finset (Finset (Fin n)) :=
    (Finset.powerset (Finset.univ : Finset (Fin n))).filter (fun s => s.card ≤ r)
  have hA_eq :
      A = (Finset.range (r + 1)).biUnion
        (fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))) := by
    ext s
    simp [A, Finset.mem_powersetCard]
  have hA_card_nat :
      A.card = (Finset.range (r + 1)).sum fun j => Nat.choose n j := by
    rw [hA_eq]
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl ?_
      intro j hj
      simp [Finset.card_powersetCard]
    · exact (Finset.pairwise_disjoint_powersetCard
        (Finset.univ : Finset (Fin n))).set_pairwise _
  have hA_card_real :
      (A.card : ℝ) = (Finset.range (r + 1)).sum fun j => (Nat.choose n j : ℝ) := by
    norm_num [hA_card_nat]
  have hA_nonempty : A.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [A]
  have hn_pos_real : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hn)
  have hr_div_half : (r : ℝ) / (n : ℝ) ≤ (1 : ℝ) / 2 := by
    have hr_real : (2 : ℝ) * (r : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hr
    rw [div_le_iff₀ hn_pos_real]
    nlinarith
  have hr_div_nonneg : 0 ≤ (r : ℝ) / (n : ℝ) := by
    positivity
  let Ω : Type := {s : Finset (Fin n) // s ∈ A}
  letI : Fintype Ω := by
    dsimp [Ω]
    infer_instance
  letI : Nonempty Ω := by
    rcases hA_nonempty with ⟨s, hs⟩
    exact ⟨⟨s, hs⟩⟩
  let U : FiniteProbabilityLaw Ω := UniformProbabilityLaw Ω
  let enc : Ω → (Fin n → Bool) := fun s i => i ∈ s.1
  let vectorLaw : FiniteProbabilityLaw (Fin n → Bool) := FinitePushforward U enc
  let decode (x : Fin n → Bool) : Ω :=
    if hx : (Finset.univ.filter fun i : Fin n => x i).card ≤ r then
      ⟨Finset.univ.filter fun i : Fin n => x i, by
        simp [A, hx]⟩
    else
      ⟨∅, by simp [A]⟩
  have hdecode_enc : ∀ s : Ω, decode (enc s) = s := by
    intro s
    dsimp [decode, enc]
    have hs_card : s.1.card ≤ r := by
      have hsA : s.1 ∈ A := s.2
      change s.1 ∈
        (Finset.powerset (Finset.univ : Finset (Fin n))).filter
          (fun s => s.card ≤ r) at hsA
      exact (Finset.mem_filter.mp hsA).2
    rw [dif_pos ?_]
    · ext i
      simp
    · convert hs_card
      ext i
      simp
  have hvector_entropy :
      FiniteEntropy vectorLaw = FiniteEntropy U := by
    have hinv :
        ∀ s : Ω, U.mass s ≠ 0 → decode (enc s) = s := by
      intro s _hs
      exact hdecode_enc s
    exact ((EntropyDeterministicMap U enc).2 decode hinv).symm
  have hU_entropy_card :
      FiniteEntropy U = Real.log (Fintype.card Ω : ℝ) := by
    exact (EntropyRangeBound U).2.2.mpr (by
      intro s
      simp [U, UniformProbabilityLaw])
  have hΩ_card : Fintype.card Ω = A.card := by
    classical
    dsimp [Ω]
    simpa using Fintype.card_coe (s := A)
  have hvector_entropy_A :
      FiniteEntropy vectorLaw = Real.log (A.card : ℝ) := by
    rw [hvector_entropy, hU_entropy_card, hΩ_card]
  have hsubadd :
      Real.log (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin n)).sum
          (fun i => FiniteEntropy (FiniteMarginalAt vectorLaw i)) := by
    simpa [hvector_entropy_A] using (EntropySubadditivity vectorLaw).1
  let p : Fin n → ℝ := fun i => (FiniteMarginalAt vectorLaw i).mass true
  have hp_nonneg : ∀ i, 0 ≤ p i := by
    intro i
    exact (FiniteMarginalAt vectorLaw i).nonneg true
  have hp_le_one : ∀ i, p i ≤ 1 := by
    intro i
    have hnonneg_false : 0 ≤ (FiniteMarginalAt vectorLaw i).mass false :=
      (FiniteMarginalAt vectorLaw i).nonneg false
    have htotal : (FiniteMarginalAt vectorLaw i).mass false +
        (FiniteMarginalAt vectorLaw i).mass true = 1 := by
      simpa [add_comm] using (FiniteMarginalAt vectorLaw i).total
    dsimp [p]
    linarith
  have hmarginal_bernoulli_mass :
      ∀ i b, (FiniteMarginalAt vectorLaw i).mass b =
        (BernoulliLaw (p i) (hp_nonneg i) (hp_le_one i)).mass b := by
    intro i b
    cases b
    · have htotal : (FiniteMarginalAt vectorLaw i).mass true +
          (FiniteMarginalAt vectorLaw i).mass false = 1 := by
        simpa using (FiniteMarginalAt vectorLaw i).total
      simp [BernoulliLaw, p]
      linarith
    · simp [BernoulliLaw, p]
  have hcoord_entropy :
      ∀ i, FiniteEntropy (FiniteMarginalAt vectorLaw i) = BinaryEntropy (p i) := by
    intro i
    have hentropy_eq_ber :
        FiniteEntropy (FiniteMarginalAt vectorLaw i) =
          FiniteEntropy (BernoulliLaw (p i) (hp_nonneg i) (hp_le_one i)) := by
      unfold FiniteEntropy
      refine Finset.sum_congr rfl ?_
      intro b _hb
      rw [hmarginal_bernoulli_mass i b]
    rw [hentropy_eq_ber]
    exact (BinaryEntropyBernoulli (p i) (hp_nonneg i) (hp_le_one i)).1
  have hsubadd_binary :
      Real.log (A.card : ℝ) ≤
        (Finset.univ : Finset (Fin n)).sum (fun i => BinaryEntropy (p i)) := by
    simpa [hcoord_entropy] using hsubadd
  have hp_le_r_div_n : ∀ i, p i ≤ (r : ℝ) / (n : ℝ) := by
    have hp_count (i : Fin n) :
        p i =
          (((Finset.univ : Finset Ω).filter (fun s => i ∈ s.1)).card : ℝ) /
            (Fintype.card Ω : ℝ) := by
      dsimp [p, FiniteMarginalAt, vectorLaw, FinitePushforward]
      have hfiber := Finset.sum_fiberwise_eq_sum_filter
        (s := (Finset.univ : Finset Ω))
        (t := ((Finset.univ : Finset (Fin n → Bool)).filter (fun x => x i = true)))
        (g := enc) (f := U.mass)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfiber
      have hcollapse :
          (∑ t ∈ ({s | s i = true} : Finset (Fin n → Bool)),
            ((Finset.univ : Finset Ω).filter (fun s => enc s = t)).sum U.mass) =
            ∑ s with (fun s : Ω => enc s i = true) s, U.mass s := by
        simpa using hfiber
      have hconst :
          (∑ s with enc s i = true, U.mass s) =
            (((Finset.univ : Finset Ω).filter (fun s => i ∈ s.1)).card : ℝ) /
              (Fintype.card Ω : ℝ) := by
        simp [enc, U, UniformProbabilityLaw, div_eq_mul_inv, Finset.sum_const,
          nsmul_eq_mul]
      convert hcollapse.trans hconst using 2
      · ext x
        simp
      · congr 1
        ext y
        simp
    let c : Fin n → ℕ := fun i =>
      ((Finset.univ : Finset Ω).filter (fun s => i ∈ s.1)).card
    have hc_eq (i k : Fin n) : c i = c k := by
      let σ : Equiv.Perm (Fin n) := Equiv.swap i k
      let e : {s : Ω // i ∈ s.1} ≃ {s : Ω // k ∈ s.1} := {
        toFun s := ⟨⟨s.1.1.image σ, by
          have hs_card : s.1.1.card ≤ r := by
            exact (Finset.mem_filter.mp s.1.2).2
          simp [A, hs_card, Finset.card_image_of_injective _ σ.injective]⟩, by
          change k ∈ s.1.1.image σ
          rw [Finset.mem_image]
          refine ⟨i, s.2, ?_⟩
          simp [σ]⟩
        invFun s := ⟨⟨s.1.1.image σ, by
          have hs_card : s.1.1.card ≤ r := by
            exact (Finset.mem_filter.mp s.1.2).2
          simp [A, hs_card, Finset.card_image_of_injective _ σ.injective]⟩, by
          change i ∈ s.1.1.image σ
          rw [Finset.mem_image]
          refine ⟨k, s.2, ?_⟩
          simp [σ]⟩
        left_inv s := by
          ext x
          simp [σ]
        right_inv s := by
          ext x
          simp [σ]
      }
      have hcard := Fintype.card_congr e
      dsimp [c]
      rw [← Finset.card_subtype, ← Finset.card_subtype]
      simpa using hcard
    have hc_sum :
        (Finset.univ : Finset (Fin n)).sum c =
          (Finset.univ : Finset Ω).sum (fun s => s.1.card) := by
      dsimp [c]
      calc
        (Finset.univ : Finset (Fin n)).sum
            (fun i => ((Finset.univ : Finset Ω).filter (fun s => i ∈ s.1)).card)
            =
            (Finset.univ : Finset (Fin n)).sum
              (fun i => (Finset.univ : Finset Ω).sum
                (fun s => if i ∈ s.1 then 1 else 0)) := by
              refine Finset.sum_congr rfl ?_
              intro i _hi
              rw [Finset.card_filter]
        _ =
            (Finset.univ : Finset Ω).sum
              (fun s => (Finset.univ : Finset (Fin n)).sum
                (fun i => if i ∈ s.1 then 1 else 0)) := by
              rw [Finset.sum_comm]
        _ = (Finset.univ : Finset Ω).sum (fun s => s.1.card) := by
              refine Finset.sum_congr rfl ?_
              intro s _hs
              rw [← Finset.card_filter]
              congr 1
              ext x
              simp
    have hc_total_le : (Finset.univ : Finset (Fin n)).sum c ≤ r * Fintype.card Ω := by
      rw [hc_sum]
      calc
        (Finset.univ : Finset Ω).sum (fun s => s.1.card)
            ≤ (Finset.univ : Finset Ω).sum (fun _s => r) := by
              refine Finset.sum_le_sum ?_
              intro s _hs
              exact (Finset.mem_filter.mp s.2).2
        _ = r * Fintype.card Ω := by
              simp [Finset.card_univ, mul_comm]
    have hc_mul_le (i : Fin n) : n * c i ≤ r * Fintype.card Ω := by
      have hsum_eq : (Finset.univ : Finset (Fin n)).sum c = n * c i := by
        calc
          (Finset.univ : Finset (Fin n)).sum c =
              (Finset.univ : Finset (Fin n)).sum (fun _k => c i) := by
                refine Finset.sum_congr rfl ?_
                intro k _hk
                exact hc_eq k i
          _ = n * c i := by
                simp [Finset.card_univ]
      rw [← hsum_eq]
      exact hc_total_le
    intro i
    have hΩ_pos_real : 0 < (Fintype.card Ω : ℝ) := by
      exact Nat.cast_pos.mpr (Fintype.card_pos)
    have hreal : (n : ℝ) * (c i : ℝ) ≤ (r : ℝ) * (Fintype.card Ω : ℝ) := by
      exact_mod_cast hc_mul_le i
    have hdiv :
        (c i : ℝ) / (Fintype.card Ω : ℝ) ≤ (r : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hΩ_pos_real hn_pos_real]
      nlinarith
    rw [hp_count i]
    exact hdiv
  have hentropy_coord_bound :
      ∀ i, BinaryEntropy (p i) ≤ BinaryEntropy ((r : ℝ) / (n : ℝ)) := by
    intro i
    exact BinaryEntropyMonotoneHalf (hp_nonneg i) (hp_le_r_div_n i) hr_div_half
  have hlog_le :
      Real.log (A.card : ℝ) ≤
        (n : ℝ) * BinaryEntropy ((r : ℝ) / (n : ℝ)) := by
    calc
      Real.log (A.card : ℝ) ≤
          (Finset.univ : Finset (Fin n)).sum (fun i => BinaryEntropy (p i)) := hsubadd_binary
      _ ≤ (Finset.univ : Finset (Fin n)).sum
          (fun _i : Fin n => BinaryEntropy ((r : ℝ) / (n : ℝ))) := by
          exact Finset.sum_le_sum (by
            intro i _hi
            exact hentropy_coord_bound i)
      _ = (n : ℝ) * BinaryEntropy ((r : ℝ) / (n : ℝ)) := by
          simp [Finset.card_univ, nsmul_eq_mul]
  have hA_card_pos : 0 < (A.card : ℝ) := by
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr hA_nonempty)
  have hA_card_exp_log : Real.exp (Real.log (A.card : ℝ)) = (A.card : ℝ) := by
    exact Real.exp_log hA_card_pos
  have hA_card_bound :
      (A.card : ℝ) ≤ Real.exp ((n : ℝ) * BinaryEntropy ((r : ℝ) / (n : ℝ))) := by
    calc
      (A.card : ℝ) = Real.exp (Real.log (A.card : ℝ)) := hA_card_exp_log.symm
      _ ≤ Real.exp ((n : ℝ) * BinaryEntropy ((r : ℝ) / (n : ℝ))) :=
          Real.exp_le_exp.mpr hlog_le
  rw [← hA_card_real]
  exact hA_card_bound

end EntropyMethodsFormalization
