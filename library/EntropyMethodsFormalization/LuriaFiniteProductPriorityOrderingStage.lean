import EntropyMethodsFormalization.LuriaFiniteProductPriorityLowerTailFirstnessStage

universe u v w x

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaFiniteProductPriorityOrderingStage]
structure LuriaFiniteProductPriorityOrderingStage {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V)
    extends LuriaFiniteProductPriorityLowerTailFirstnessStage.{u, v, w, x} matchingEdge where
-- BODY
  priority_tie_unconditionalExpectation_eq_zero :
    ∀ {u v : V}, u ≠ v →
      C.unconditionalExpectation
        (fun ω => if C.priority ω u = C.priority ω v then (1 : ℝ) else 0) = 0
  priorityOrdering_respects_strict_priority :
    ∀ (ω : C.PrioritySample) {u v : V},
      C.priority ω v < C.priority ω u →
        ((C.priorityOrdering ω) u).val < ((C.priorityOrdering ω) v).val
  orderingExpectation_eq_orderLaw_sum :
    ∀ F : (V ≃ Fin (Fintype.card V)) → ℝ,
      C.unconditionalExpectation (fun ω => F (C.priorityOrdering ω)) =
        (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
          (fun ρ => C.priorityOrderingLaw.mass ρ * F ρ)

end EntropyMethodsFormalization
