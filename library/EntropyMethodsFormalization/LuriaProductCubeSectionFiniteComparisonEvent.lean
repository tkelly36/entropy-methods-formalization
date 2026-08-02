import EntropyMethodsFormalization.LuriaProductCubeFiniteComparisonEvent

universe u

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeSectionFiniteComparisonEvent]
theorem LuriaProductCubeSectionFiniteComparisonEvent {V : Type u}
    [Fintype V] [DecidableEq V] :
    ∀ (v : V) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1),
      ∀ B : LuriaProductCube V → Prop,
        LuriaProductCubeFiniteComparisonEvent B →
          ∃ D : LuriaProductCube V → Prop,
            LuriaProductCubeFiniteComparisonEvent D ∧
              ∀ η : LuriaProductCube V,
                (D η ↔
                  B ⟨Function.update η.1 v t, by
                    intro a
                    by_cases ha : a = v
                    · subst ha
                      simp [Function.update]
                      exact ⟨ht0, ht1⟩
                    · simpa [Function.update, ha] using η.2 a⟩) := by
-- BODY
  intro v t ht0 ht1 B hB
  induction hB with
  | whole =>
      refine ⟨fun _ => True, LuriaProductCubeFiniteComparisonEvent.whole, ?_⟩
      intro η
      simp
  | priority_lt_priority a b =>
      by_cases ha : a = v
      · by_cases hb : b = v
        · refine ⟨fun η => η.1 v < η.1 v,
            LuriaProductCubeFiniteComparisonEvent.priority_lt_priority v v, ?_⟩
          intro η
          simp [Function.update, ha, hb]
        · subst ha
          refine ⟨fun η => t < η.1 b,
            LuriaProductCubeFiniteComparisonEvent.const_lt_priority b t, ?_⟩
          intro η
          simp [Function.update, hb]
      · by_cases hb : b = v
        · subst hb
          refine ⟨fun η => η.1 a < t,
            LuriaProductCubeFiniteComparisonEvent.priority_lt_const a t, ?_⟩
          intro η
          simp [Function.update, ha]
        · refine ⟨fun η => η.1 a < η.1 b,
            LuriaProductCubeFiniteComparisonEvent.priority_lt_priority a b, ?_⟩
          intro η
          simp [Function.update, ha, hb]
  | priority_eq_priority a b =>
      by_cases ha : a = v
      · by_cases hb : b = v
        · subst ha
          subst hb
          refine ⟨fun _ => True, LuriaProductCubeFiniteComparisonEvent.whole, ?_⟩
          intro η
          simp [Function.update]
        · subst ha
          refine ⟨fun η => ¬ η.1 b < t ∧ ¬ t < η.1 b,
            LuriaProductCubeFiniteComparisonEvent.inter _ _
              (LuriaProductCubeFiniteComparisonEvent.compl _
                (LuriaProductCubeFiniteComparisonEvent.priority_lt_const b t))
              (LuriaProductCubeFiniteComparisonEvent.compl _
                (LuriaProductCubeFiniteComparisonEvent.const_lt_priority b t)), ?_⟩
          intro η
          simp [Function.update, hb]
          constructor
          · intro h
            exact le_antisymm h.1 h.2
          · intro h
            subst h
            exact ⟨le_rfl, le_rfl⟩
      · by_cases hb : b = v
        · subst hb
          refine ⟨fun η => ¬ η.1 a < t ∧ ¬ t < η.1 a,
            LuriaProductCubeFiniteComparisonEvent.inter _ _
              (LuriaProductCubeFiniteComparisonEvent.compl _
                (LuriaProductCubeFiniteComparisonEvent.priority_lt_const a t))
              (LuriaProductCubeFiniteComparisonEvent.compl _
                (LuriaProductCubeFiniteComparisonEvent.const_lt_priority a t)), ?_⟩
          intro η
          simp [Function.update, ha]
          constructor
          · intro h
            exact le_antisymm h.2 h.1
          · intro h
            subst h
            exact ⟨le_rfl, le_rfl⟩
        · refine ⟨fun η => η.1 a = η.1 b,
            LuriaProductCubeFiniteComparisonEvent.priority_eq_priority a b, ?_⟩
          intro η
          simp [Function.update, ha, hb]
  | priority_lt_const a c =>
      by_cases ha : a = v
      · subst ha
        by_cases htc : t < c
        · refine ⟨fun _ => True, LuriaProductCubeFiniteComparisonEvent.whole, ?_⟩
          intro η
          simp [Function.update, htc]
        · refine ⟨fun η => η.1 a < η.1 a,
            LuriaProductCubeFiniteComparisonEvent.priority_lt_priority a a, ?_⟩
          intro η
          simp [Function.update, htc]
      · refine ⟨fun η => η.1 a < c,
          LuriaProductCubeFiniteComparisonEvent.priority_lt_const a c, ?_⟩
        intro η
        simp [Function.update, ha]
  | const_lt_priority a c =>
      by_cases ha : a = v
      · subst ha
        by_cases hct : c < t
        · refine ⟨fun _ => True, LuriaProductCubeFiniteComparisonEvent.whole, ?_⟩
          intro η
          simp [Function.update, hct]
        · refine ⟨fun η => η.1 a < η.1 a,
            LuriaProductCubeFiniteComparisonEvent.priority_lt_priority a a, ?_⟩
          intro η
          simp [Function.update, hct]
      · refine ⟨fun η => c < η.1 a,
          LuriaProductCubeFiniteComparisonEvent.const_lt_priority a c, ?_⟩
        intro η
        simp [Function.update, ha]
  | compl B hB ih =>
      rcases ih with ⟨D, hD, hsec⟩
      refine ⟨fun η => ¬ D η, LuriaProductCubeFiniteComparisonEvent.compl D hD, ?_⟩
      intro η
      simp [hsec η]
  | inter B D hB hD ihB ihD =>
      rcases ihB with ⟨B', hB', hsecB⟩
      rcases ihD with ⟨D', hD', hsecD⟩
      refine ⟨fun η => B' η ∧ D' η,
        LuriaProductCubeFiniteComparisonEvent.inter B' D' hB' hD', ?_⟩
      intro η
      simp [hsecB η, hsecD η]
  | union B D hB hD ihB ihD =>
      rcases ihB with ⟨B', hB', hsecB⟩
      rcases ihD with ⟨D', hD', hsecD⟩
      refine ⟨fun η => B' η ∨ D' η,
        LuriaProductCubeFiniteComparisonEvent.union B' D' hB' hD', ?_⟩
      intro η
      simp [hsecB η, hsecD η]

end EntropyMethodsFormalization
