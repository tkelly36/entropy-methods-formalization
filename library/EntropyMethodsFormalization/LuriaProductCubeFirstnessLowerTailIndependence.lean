import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import EntropyMethodsFormalization.LuriaProductCubeLowerTailSectionProbability

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeFirstnessLowerTailIndependence]
theorem LuriaProductCubeFirstnessLowerTailIndependence {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    ∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A →
      Disjoint A (matchingEdge v) → 0 ≤ t → t ≤ 1 →
        (if 0 ≤ t ∧ t ≤ 1 then
          if LuriaProductCubeConditionalProbability v t
                (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) = 0 then
            LuriaProductCubeConditionalProbability v t
              (fun ω => ∀ u ∈ A, ω.1 u < t)
          else
            LuriaProductCubeConditionalProbability v t
                (fun ω =>
                  (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) ∧
                    (∀ u ∈ A, ω.1 u < t)) /
              LuriaProductCubeConditionalProbability v t
                (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
        else
          0) =
          t ^ A.card := by
-- BODY
  classical
  intro v t A hvA hAdisj ht0 ht1
  let E : Finset V := (matchingEdge v).erase v
  have hF :
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) =
        LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ E, ω.1 u < t) := by
    apply congrArg (LuriaProductCubeConditionalProbability v t)
    funext ω
    apply propext
    constructor
    · intro h u hu
      exact h u (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu)
    · intro h u hum huv
      exact h u (Finset.mem_erase.mpr ⟨huv, hum⟩)
  have hvE : v ∉ E := by
    simp [E]
  have hvUnion : v ∉ E ∪ A := by
    simp [hvE, hvA]
  have hEA : Disjoint E A := by
    rw [Finset.disjoint_left]
    intro u huE huA
    exact (Finset.disjoint_left.mp hAdisj) huA (Finset.mem_of_mem_erase huE)
  have hInter :
      LuriaProductCubeConditionalProbability v t
          (fun ω =>
            (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) ∧
              (∀ u ∈ A, ω.1 u < t)) =
        LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ E ∪ A, ω.1 u < t) := by
    apply congrArg (LuriaProductCubeConditionalProbability v t)
    funext ω
    apply propext
    constructor
    · intro h u hu
      rcases Finset.mem_union.mp hu with huE | huA
      · exact h.1 u (Finset.mem_of_mem_erase huE) (Finset.ne_of_mem_erase huE)
      · exact h.2 u huA
    · intro h
      constructor
      · intro u hum huv
        exact h u (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨huv, hum⟩)))
      · intro u huA
        exact h u (Finset.mem_union.mpr (Or.inr huA))
  have hAprob :
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ A, ω.1 u < t) =
        t ^ A.card :=
    LuriaProductCubeLowerTailSectionProbability.1 v t A hvA ht0 ht1
  have hEprob :
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ E, ω.1 u < t) =
        t ^ E.card :=
    LuriaProductCubeLowerTailSectionProbability.1 v t E hvE ht0 ht1
  have hUnionprob :
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ E ∪ A, ω.1 u < t) =
        t ^ (E ∪ A).card :=
    LuriaProductCubeLowerTailSectionProbability.1 v t (E ∪ A) hvUnion ht0 ht1
  have hcard : (E ∪ A).card = E.card + A.card :=
    Finset.card_union_of_disjoint hEA
  simp [ht0, ht1]
  by_cases hden :
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) = 0
  · simp [hden, hAprob]
  · simp [hden]
    have hpow_ne : t ^ E.card ≠ 0 := by
      intro hzero
      apply hden
      rw [hF, hEprob, hzero]
    calc
      LuriaProductCubeConditionalProbability v t
            (fun ω =>
              (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) ∧
                (∀ u ∈ A, ω.1 u < t)) /
          LuriaProductCubeConditionalProbability v t
            (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
          = t ^ (E ∪ A).card / t ^ E.card := by
              rw [hInter, hUnionprob, hF, hEprob]
      _ = t ^ (E.card + A.card) / t ^ E.card := by
              rw [hcard]
      _ = t ^ A.card := by
              rw [pow_add]
              exact mul_div_cancel_left₀ (t ^ A.card) hpow_ne

end EntropyMethodsFormalization
