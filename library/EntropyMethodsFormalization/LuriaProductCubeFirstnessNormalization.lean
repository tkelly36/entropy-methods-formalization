import EntropyMethodsFormalization.LuriaProductCubeBoundedFiniteComparison
import EntropyMethodsFormalization.LuriaProductCubeConditionalProbabilityInterZero
import EntropyMethodsFormalization.LuriaProductCubeFiniteLinearity

universe u w

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeFirstnessNormalization]
theorem LuriaProductCubeFirstnessNormalization {V : Type u}
    [Fintype V] [DecidableEq V] (matchingEdge : V → Finset V) :
    ∀ (v : V) (t : ℝ) (G : LuriaProductCube V → ℝ),
      LuriaProductCubeBoundedFiniteComparison.{u, w} G →
        LuriaProductCubeConditionalExpectation v t
            (fun ω =>
              letI := Classical.decPred
                (fun ω : LuriaProductCube V =>
                  ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
              if (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) then G ω else 0) =
          LuriaProductCubeConditionalProbability v t
              (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) *
            (if 0 ≤ t ∧ t ≤ 1 then
              if LuriaProductCubeConditionalProbability v t
                    (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) = 0 then
                LuriaProductCubeConditionalExpectation v t G
              else
                LuriaProductCubeConditionalExpectation v t
                    (fun ω =>
                      letI := Classical.decPred
                        (fun ω : LuriaProductCube V =>
                          ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
                      if (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) then G ω else 0) /
                  LuriaProductCubeConditionalProbability v t
                    (fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
            else
              0) := by
-- BODY
  classical
  intro v t G hG
  let F : LuriaProductCube V → Prop :=
    fun ω => ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t
  have hFerase :
      LuriaProductCubeFiniteComparisonEvent
        (fun ω : LuriaProductCube V => ∀ u ∈ (matchingEdge v).erase v, ω.1 u < t) := by
    induction (matchingEdge v).erase v using Finset.induction_on with
    | empty =>
        convert (LuriaProductCubeFiniteComparisonEvent.whole
          (V := V)) using 1
        ext ω
        simp
    | insert a s ha ih =>
        have hA :
            LuriaProductCubeFiniteComparisonEvent
              (fun ω : LuriaProductCube V => ω.1 a < t) :=
          LuriaProductCubeFiniteComparisonEvent.priority_lt_const a t
        have hInter :
            LuriaProductCubeFiniteComparisonEvent
              (fun ω : LuriaProductCube V =>
                (ω.1 a < t) ∧ (∀ u ∈ s, ω.1 u < t)) :=
          LuriaProductCubeFiniteComparisonEvent.inter
            (fun ω : LuriaProductCube V => ω.1 a < t)
            (fun ω : LuriaProductCube V => ∀ u ∈ s, ω.1 u < t) hA ih
        convert hInter using 1
        ext ω
        simp
  have hF : LuriaProductCubeFiniteComparisonEvent F := by
    convert hFerase using 1
    ext ω
    simp only [F, Finset.mem_erase]
    constructor
    · intro h u hu
      exact h u hu.2 hu.1
    · intro h u hu huv
      exact h u ⟨huv, hu⟩
  have hleft_zero
      (hp : LuriaProductCubeConditionalProbability v t F = 0) :
      LuriaProductCubeConditionalExpectation v t
          (fun ω => if F ω then G ω else 0) = 0 := by
    induction hG with
    | const c =>
        have hlin := (LuriaProductCubeFiniteLinearity (V := V)).2
          v t PUnit (fun _ : PUnit => c)
          (fun _ : PUnit => F) (fun _ => hF)
        have hfun :
            (fun ω : LuriaProductCube V => if F ω then c else 0) =
              fun ω =>
                (Finset.univ : Finset PUnit).sum
                  (fun i => (fun _ : PUnit => c) i *
                    if (fun _ : PUnit => F) i ω then (1 : ℝ) else 0) := by
          ext ω
          by_cases hω : F ω <;> simp [hω]
        rw [hfun, hlin]
        have hpCE :
            LuriaProductCubeConditionalExpectation v t
              (fun ω => if F ω then (1 : ℝ) else 0) = 0 := by
          rw [LuriaProductCubeConditionalProbability] at hp
          convert hp using 2
          ext ω
          by_cases hω : F ω <;> simp [hω]
        simp [hpCE]
    | indicator B hB =>
        have hinter :=
          LuriaProductCubeConditionalProbabilityInterZero
            (V := V) v t F B hF hB hp
        have hfun :
            (fun ω : LuriaProductCube V => if F ω then (if B ω then (1 : ℝ) else 0) else 0) =
              fun ω => if F ω ∧ B ω then (1 : ℝ) else 0 := by
          ext ω
          by_cases hFω : F ω <;> by_cases hBω : B ω <;> simp [hFω, hBω]
        rw [hfun]
        change LuriaProductCubeConditionalExpectation v t
          (fun ω => if F ω ∧ B ω then (1 : ℝ) else 0) = 0
        rw [LuriaProductCubeConditionalProbability] at hinter
        convert hinter using 2
        ext ω
        by_cases hω : F ω ∧ B ω <;> simp [hω]
    | finite_linear_combination ι c B hB =>
        let FB : ι → LuriaProductCube V → Prop := fun i ω => F ω ∧ B i ω
        let n : Nat := Fintype.card ι
        let e : ι ≃ Fin n := Fintype.equivFin ι
        let cFin : Fin n → ℝ := fun j => c (e.symm j)
        let FBFin : Fin n → LuriaProductCube V → Prop := fun j => FB (e.symm j)
        have hFB : ∀ i, LuriaProductCubeFiniteComparisonEvent (FB i) := by
          intro i
          exact LuriaProductCubeFiniteComparisonEvent.inter F (B i) hF (hB i)
        have hFBFin : ∀ j, LuriaProductCubeFiniteComparisonEvent (FBFin j) := by
          intro j
          exact hFB (e.symm j)
        have hlin := (LuriaProductCubeFiniteLinearity (V := V)).2
          v t (Fin n) cFin FBFin hFBFin
        have hfun :
            (fun ω : LuriaProductCube V =>
              if F ω then
                (Finset.univ : Finset ι).sum
                  (fun i => c i * if B i ω then (1 : ℝ) else 0)
              else
                0) =
              fun ω =>
                (Finset.univ : Finset (Fin n)).sum
                  (fun j => cFin j * if FBFin j ω then (1 : ℝ) else 0) := by
          ext ω
          have hreindex :
              (Finset.univ : Finset ι).sum
                  (fun i => if FB i ω then c i else 0) =
                (Finset.univ : Finset (Fin n)).sum
                  (fun j => if FBFin j ω then cFin j else 0) := by
            symm
            exact Finset.sum_equiv e.symm (by intro x; simp)
              (by intro x hx; rfl)
          by_cases hFω : F ω
          · simp [FB, hFω]
            symm
            exact Finset.sum_equiv e.symm (by intro x; simp)
              (by intro x hx; simp [FBFin, FB, cFin, hFω])
          · simp [FB, hFω]
            symm
            apply Finset.sum_eq_zero
            intro j hj
            simp [FBFin, FB, hFω]
        rw [hfun, hlin]
        apply Finset.sum_eq_zero
        intro j hj
        have hzero_i :
            LuriaProductCubeConditionalProbability v t (FBFin j) = 0 := by
          dsimp [FBFin]
          exact LuriaProductCubeConditionalProbabilityInterZero
            (V := V) v t F (B (e.symm j)) hF (hB (e.symm j)) hp
        have hzeroCE :
            LuriaProductCubeConditionalExpectation v t
              (fun ω => if FBFin j ω then (1 : ℝ) else 0) = 0 := by
          rw [LuriaProductCubeConditionalProbability] at hzero_i
          convert hzero_i using 2
          ext ω
          by_cases hω : FBFin j ω <;> simp [hω]
        simp [hzeroCE]
  have hmain :
      LuriaProductCubeConditionalExpectation v t
          (fun ω => if F ω then G ω else 0) =
        LuriaProductCubeConditionalProbability v t F *
          (if 0 ≤ t ∧ t ≤ 1 then
            if LuriaProductCubeConditionalProbability v t F = 0 then
              LuriaProductCubeConditionalExpectation v t G
            else
              LuriaProductCubeConditionalExpectation v t
                  (fun ω => if F ω then G ω else 0) /
                LuriaProductCubeConditionalProbability v t F
          else
            0) := by
    by_cases ht : 0 ≤ t ∧ t ≤ 1
    · by_cases hp : LuriaProductCubeConditionalProbability v t F = 0
      · have hz := hleft_zero hp
        simp [ht, hp, hz]
      · simp [ht, hp]
        field_simp [hp]
    · simp [LuriaProductCubeConditionalProbability,
        LuriaProductCubeConditionalExpectation, ht]
  have hFG :
      (fun ω : LuriaProductCube V =>
        letI := Classical.decPred
          (fun ω : LuriaProductCube V =>
            ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t)
        if (∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t) then G ω else 0) =
        (fun ω => if F ω then G ω else 0) := by
    ext ω
    by_cases hω : ∀ u ∈ matchingEdge v, u ≠ v → ω.1 u < t <;>
      simp [F, hω]
  rw [hFG]
  simpa [F] using hmain

end EntropyMethodsFormalization
