import EntropyMethodsFormalization.EntropyDeterministicMap
import EntropyMethodsFormalization.EntropyChainRuleFixedOrder
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FinitePushforwardComp

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyChainRule]
theorem EntropyChainRule {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] [Fintype ((i : Fin m) → Ω i)]
    (p : FiniteProbabilityLaw ((i : Fin m) → Ω i)) :
    let fixedEntropySum : ℝ :=
      (Finset.univ : Finset (Fin m)).sum (fun i =>
        FiniteConditionalEntropy
          (FinitePushforward p
            (fun x =>
              (x i,
                fun j : Fin i.val =>
                  x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩))));
    FiniteEntropy p = fixedEntropySum ∧
      ∀ {Θ : Type*} [Fintype Θ],
        (q : FiniteProbabilityLaw Θ) →
        (order : Θ → Fin m ≃ Fin m) →
          let orderedEntropyAverage : ℝ :=
          (Finset.univ : Finset Θ).sum (fun θ =>
            q.mass θ *
              ((Finset.univ : Finset (Fin m)).sum (fun a =>
                FiniteConditionalEntropy
                  (FinitePushforward p
                    (fun x =>
                      (x ((order θ).symm a),
                        fun b : Fin a.val =>
                          x ((order θ).symm
                            ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))))));
          FiniteEntropy p = orderedEntropyAverage := by
-- BODY
  classical
  constructor
  · exact EntropyChainRuleFixedOrder p
  · intro Θ hΘ q order
    let inner : Θ → ℝ := fun θ =>
      (Finset.univ : Finset (Fin m)).sum (fun a =>
        FiniteConditionalEntropy
          (FinitePushforward p
            (fun x =>
              (x ((order θ).symm a),
                fun b : Fin a.val =>
                  x ((order θ).symm
                    ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))))
    have hinner : ∀ θ, inner θ = FiniteEntropy p := by
      intro θ
      let eθ : ((i : Fin m) → Ω i) ≃ ((a : Fin m) → Ω ((order θ).symm a)) :=
        Equiv.piCongrLeft' Ω (order θ)
      let pθ : FiniteProbabilityLaw ((a : Fin m) → Ω ((order θ).symm a)) :=
        FinitePushforward p eθ
      have hfixedθ :
          FiniteEntropy pθ =
            (Finset.univ : Finset (Fin m)).sum (fun a =>
              FiniteConditionalEntropy
                (FinitePushforward pθ
                  (fun y =>
                    (y a,
                      fun b : Fin a.val =>
                        y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := by
        exact EntropyChainRuleFixedOrder pθ
      have hsumθ :
          (Finset.univ : Finset (Fin m)).sum (fun a =>
              FiniteConditionalEntropy
                (FinitePushforward pθ
                  (fun y =>
                    (y a,
                      fun b : Fin a.val =>
                        y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) =
            inner θ := by
        refine Finset.sum_congr rfl ?_
        intro a ha
        have hcomp :
            FinitePushforward pθ
                (fun y =>
                  (y a,
                    fun b : Fin a.val =>
                      y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)) =
              FinitePushforward p
                (fun x =>
                  (x ((order θ).symm a),
                    fun b : Fin a.val =>
                      x ((order θ).symm
                        ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))) := by
          dsimp [pθ]
          simpa [eθ, Equiv.piCongrLeft'] using
            (FinitePushforwardComp p eθ
              (fun y =>
                (y a,
                  fun b : Fin a.val =>
                    y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))
        rw [hcomp]
      have hinv :
          FiniteEntropy p = FiniteEntropy pθ := by
        exact (EntropyDeterministicMap p eθ).2 eθ.symm
          (by
            intro x hx
            exact eθ.left_inv x)
      calc
        inner θ =
            (Finset.univ : Finset (Fin m)).sum (fun a =>
              FiniteConditionalEntropy
                (FinitePushforward pθ
                  (fun y =>
                    (y a,
                      fun b : Fin a.val =>
                        y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := hsumθ.symm
        _ = FiniteEntropy pθ := hfixedθ.symm
        _ = FiniteEntropy p := hinv.symm
    dsimp
    calc
      FiniteEntropy p = (Finset.univ : Finset Θ).sum (fun θ => q.mass θ * FiniteEntropy p) := by
        rw [← Finset.sum_mul, q.total]
        ring
      _ = (Finset.univ : Finset Θ).sum (fun θ => q.mass θ * inner θ) := by
        refine Finset.sum_congr rfl ?_
        intro θ hθ
        rw [hinner θ]

end EntropyMethodsFormalization
