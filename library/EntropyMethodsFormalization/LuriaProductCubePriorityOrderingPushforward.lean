import EntropyMethodsFormalization.LuriaProductCubePriorityOrderingLaw
import EntropyMethodsFormalization.LuriaProductCubeFiniteLinearity

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubePriorityOrderingPushforward]
theorem LuriaProductCubePriorityOrderingPushforward {V : Type u}
    [Fintype V] [DecidableEq V]
    (F : (V ≃ Fin (Fintype.card V)) → ℝ) :
    LuriaProductCubeUnconditionalExpectation (V := V)
      (fun ω => F (LuriaProductCubePriorityOrdering ω)) =
      (Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum
        (fun ρ =>
          (LuriaProductCubePriorityOrderingLaw (V := V)).mass ρ * F ρ) := by
-- BODY
  classical
  let S := V ≃ Fin (Fintype.card V)
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let B : Fin (Fintype.card S) → LuriaProductCube V → Prop := fun i =>
    Classical.choose (LuriaProductCubePriorityOrderingCellSupport (V := V) (e.symm i))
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
      (ι := Fin (Fintype.card S)) (c := fun i => F (e.symm i)) B hBfinite
  have hpoint :
      (fun ω : LuriaProductCube V =>
        (Finset.univ : Finset (Fin (Fintype.card S))).sum
          (fun i => F (e.symm i) * if B i ω then (1 : ℝ) else 0)) =
      fun ω => F (LuriaProductCubePriorityOrdering ω) := by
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
          (fun i => F (e.symm i) * if B i ω then (1 : ℝ) else 0)
          =
          ((Finset.univ : Finset (Fin (Fintype.card S))).filter
            (fun i => B i ω)).sum (fun i => F (e.symm i)) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl ?_
            intro i hi
            by_cases hcell : B i ω <;> simp [hcell]
      _ = ({e (LuriaProductCubePriorityOrdering ω)} :
            Finset (Fin (Fintype.card S))).sum (fun i => F (e.symm i)) := by
            rw [hsingle]
      _ = F (LuriaProductCubePriorityOrdering ω) := by
            simp [e]
  have hspec : ∀ ρ : S,
      (LuriaProductCubePriorityOrderingLaw (V := V)).mass ρ =
        LuriaProductCubeUnconditionalExpectation (V := V)
          (fun ω => if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0) := by
    simpa [LuriaProductCubePriorityOrderingLaw, S] using
      (Classical.choose_spec (LuriaProductCubePriorityOrderingLawExists (V := V)))
  calc
    LuriaProductCubeUnconditionalExpectation (V := V)
        (fun ω => F (LuriaProductCubePriorityOrdering ω))
        =
        LuriaProductCubeUnconditionalExpectation (V := V)
          (fun ω : LuriaProductCube V =>
            (Finset.univ : Finset (Fin (Fintype.card S))).sum
              (fun i => F (e.symm i) * if B i ω then (1 : ℝ) else 0)) := by
          rw [hpoint]
    _ =
        (Finset.univ : Finset (Fin (Fintype.card S))).sum
          (fun i =>
            F (e.symm i) *
              LuriaProductCubeUnconditionalExpectation (V := V)
                (fun ω => if B i ω then (1 : ℝ) else 0)) := hlin
    _ =
        (Finset.univ : Finset S).sum
          (fun ρ =>
            (LuriaProductCubePriorityOrderingLaw (V := V)).mass ρ * F ρ) := by
          exact (Fintype.sum_equiv e
            (fun ρ : S =>
              (LuriaProductCubePriorityOrderingLaw (V := V)).mass ρ * F ρ)
            (fun i : Fin (Fintype.card S) =>
              F (e.symm i) *
                LuriaProductCubeUnconditionalExpectation (V := V)
                  (fun ω => if B i ω then (1 : ℝ) else 0))
            (by
              intro ρ
              have hindicator :
                  (fun ω : LuriaProductCube V =>
                    if B (e ρ) ω then (1 : ℝ) else 0) =
                  fun ω => if LuriaProductCubePriorityOrdering ω = ρ then (1 : ℝ) else 0 := by
                funext ω
                by_cases hcell : B (e ρ) ω
                · have horder : LuriaProductCubePriorityOrdering ω = ρ := by
                    simpa using (hBiff (e ρ) ω).1 hcell
                  simp [hcell, horder]
                · have horder : LuriaProductCubePriorityOrdering ω ≠ ρ := by
                    intro horder
                    exact hcell (by
                      rw [hBiff (e ρ) ω]
                      simpa using horder)
                  simp [hcell, horder]
              change
                (LuriaProductCubePriorityOrderingLaw (V := V)).mass ρ * F ρ =
                  F (e.symm (e ρ)) *
                    LuriaProductCubeUnconditionalExpectation (V := V)
                      (fun ω => if B (e ρ) ω then (1 : ℝ) else 0)
              rw [Equiv.symm_apply_apply, hindicator, ← hspec ρ]
              ring)).symm

end EntropyMethodsFormalization
