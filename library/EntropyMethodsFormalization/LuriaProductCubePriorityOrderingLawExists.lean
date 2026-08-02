import EntropyMethodsFormalization.LuriaProductCubePriorityOrdering
import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingCellSupport
import EntropyMethodsFormalization.LuriaProductCubeUnconditionalExpectation
import EntropyMethodsFormalization.LuriaProductCubeAnalyticFieldFacts
import EntropyMethodsFormalization.LuriaProductCubeFiniteLinearity
import EntropyMethodsFormalization.LuriaProductCubeMeasureNormalization
import EntropyMethodsFormalization.FiniteProbabilityLaw

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrderingLawExists]
theorem LuriaProductCubePriorityOrderingLawExists {V : Type u}
    [Fintype V] [DecidableEq V] :
    ∃ q : FiniteProbabilityLaw (V ≃ Fin (Fintype.card V)),
      ∀ ρ : V ≃ Fin (Fintype.card V),
        q.mass ρ =
          LuriaProductCubeUnconditionalExpectation (V := V)
            (fun ω => if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0) := by
-- BODY
  classical
  refine ⟨
    { mass := fun ρ =>
        LuriaProductCubeUnconditionalExpectation (V := V)
          (fun ω => if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0)
      nonneg := ?_
      total := ?_ }, ?_⟩
  · intro ρ
    unfold LuriaProductCubeUnconditionalExpectation
    apply MeasureTheory.integral_nonneg
    intro ω
    by_cases hρ : LuriaProductCubePriorityOrdering ω = ρ <;> simp [hρ]
  · let S := V ≃ Fin (Fintype.card V)
    let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
    let B : Fin (Fintype.card S) → LuriaProductCube V → Prop :=
      fun i => Classical.choose
        (LuriaProductCubePriorityOrderingCellSupport (V := V) (e.symm i))
    have hBfinite : ∀ i, LuriaProductCubeFiniteComparisonEvent (B i) := by
      intro i
      exact (Classical.choose_spec
        (LuriaProductCubePriorityOrderingCellSupport (V := V) (e.symm i))).1
    have hBiff : ∀ i ω, B i ω ↔ LuriaProductCubePriorityOrdering ω = e.symm i := by
      intro i
      exact (Classical.choose_spec
        (LuriaProductCubePriorityOrderingCellSupport (V := V) (e.symm i))).2
    have hlin :=
      (LuriaProductCubeFiniteLinearity (V := V)).1
        (ι := Fin (Fintype.card S)) (c := fun _ => (1 : ℝ)) B hBfinite
    have hpoint : (fun ω : LuriaProductCube V =>
        (Finset.univ : Finset (Fin (Fintype.card S))).sum
          (fun i => (1 : ℝ) * if B i ω then (1 : ℝ) else 0)) =
        fun _ => (1 : ℝ) := by
      funext ω
      have hsingle : (Finset.univ : Finset (Fin (Fintype.card S))).filter
          (fun i => B i ω) = {e (LuriaProductCubePriorityOrdering ω)} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hi
          have hi' := (hBiff i ω).1 hi
          rw [hi']
          simp
        · intro hi
          rw [hBiff i ω]
          rw [hi]
          simp
      calc
        (Finset.univ : Finset (Fin (Fintype.card S))).sum
            (fun i => (1 : ℝ) * if B i ω then (1 : ℝ) else 0)
            =
            ((Finset.univ : Finset (Fin (Fintype.card S))).filter
              (fun i => B i ω)).sum (fun _ => (1 : ℝ)) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl ?_
              intro i hi
              by_cases hBi : B i ω <;> simp [hBi]
        _ = ({e (LuriaProductCubePriorityOrdering ω)} :
            Finset (Fin (Fintype.card S))).sum (fun _ => (1 : ℝ)) := by
              rw [hsingle]
        _ = 1 := by
              simp
    have hsumTransport :
        (Finset.univ : Finset S).sum
          (fun ρ =>
            LuriaProductCubeUnconditionalExpectation (V := V)
              (fun ω =>
                if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0))
        =
        (Finset.univ : Finset (Fin (Fintype.card S))).sum
          (fun i =>
            LuriaProductCubeUnconditionalExpectation (V := V)
              (fun ω => if B i ω then (1 : ℝ) else 0)) := by
      exact Fintype.sum_equiv e
        (fun ρ : S =>
          LuriaProductCubeUnconditionalExpectation (V := V)
            (fun ω =>
              if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0))
        (fun i : Fin (Fintype.card S) =>
          LuriaProductCubeUnconditionalExpectation (V := V)
            (fun ω => if B i ω then (1 : ℝ) else 0))
        (by
          intro ρ
          unfold LuriaProductCubeUnconditionalExpectation
          apply MeasureTheory.integral_congr_ae
          filter_upwards with ω
          by_cases hcell : LuriaProductCubePriorityOrdering ω = ρ
          · have hB : B (e ρ) ω := by
              rw [hBiff (e ρ) ω]
              simpa using hcell
            simp [hcell, hB]
          · have hBnot : ¬ B (e ρ) ω := by
              intro hB
              exact hcell (by simpa using ((hBiff (e ρ) ω).1 hB))
            simp [hcell, hBnot])
    calc
      (Finset.univ : Finset S).sum
          (fun ρ =>
            LuriaProductCubeUnconditionalExpectation (V := V)
              (fun ω =>
                if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0))
          =
          (Finset.univ : Finset (Fin (Fintype.card S))).sum
            (fun i =>
              LuriaProductCubeUnconditionalExpectation (V := V)
                (fun ω => if B i ω then (1 : ℝ) else 0)) := hsumTransport
      _ =
          (Finset.univ : Finset (Fin (Fintype.card S))).sum
            (fun i =>
              (1 : ℝ) *
                LuriaProductCubeUnconditionalExpectation (V := V)
                  (fun ω => if B i ω then (1 : ℝ) else 0)) := by
            simp
      _ =
          LuriaProductCubeUnconditionalExpectation (V := V)
            (fun ω : LuriaProductCube V =>
              (Finset.univ : Finset (Fin (Fintype.card S))).sum
                (fun i => (1 : ℝ) * if B i ω then (1 : ℝ) else 0)) := by
            exact hlin.symm
      _ =
          LuriaProductCubeUnconditionalExpectation (V := V) (fun _ => (1 : ℝ)) := by
            rw [hpoint]
      _ = 1 := (LuriaProductCubeMeasureNormalization (V := V)).2
  · intro ρ
    rfl

end EntropyMethodsFormalization
