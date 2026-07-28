import Tablet.FiniteEntropy
import Tablet.ConditionalEntropy

-- [TABLET NODE: EntropyChainRule]
lemma EntropyChainRule {Ω I : Type*} [Fintype Ω] [Fintype I] [DecidableEq I]
    {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (μ : FiniteProbability Ω) (X : (i : I) → Ω → A i) :
    (∀ order : Fin (Fintype.card I) ≃ I,
      FiniteEntropy μ (fun ω => fun i => X i ω) =
        ∑ a : Fin (Fintype.card I),
          ConditionalEntropy μ (X (order a))
            (fun ω => fun b : Fin a.val =>
              X (order (Fin.castLT b (Nat.lt_trans b.isLt a.isLt))) ω)) ∧
    (∀ ν : FiniteProbability (Fin (Fintype.card I) ≃ I),
      FiniteEntropy μ (fun ω => fun i => X i ω) =
        ∑ order : Fin (Fintype.card I) ≃ I,
          ν.prob order *
            (∑ a : Fin (Fintype.card I),
              ConditionalEntropy μ (X (order a))
                (fun ω => fun b : Fin a.val =>
                  X (order (Fin.castLT b (Nat.lt_trans b.isLt a.isLt))) ω))) := by
-- BODY
  sorry
