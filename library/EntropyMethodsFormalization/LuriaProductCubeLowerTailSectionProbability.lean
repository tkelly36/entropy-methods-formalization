import EntropyMethodsFormalization.LuriaProductCubeConditionalProbability
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

universe u

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeLowerTailSectionProbability]
theorem LuriaProductCubeLowerTailSectionProbability {V : Type u} [Fintype V]
    [DecidableEq V] :
    (∀ (v : V) (t : ℝ) (A : Finset V), v ∉ A → 0 ≤ t → t ≤ 1 →
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ A, ω.1 u < t) =
        t ^ A.card) ∧
    (∀ (v : V) (t : ℝ) (A : Finset V), t < 0 ∨ 1 < t →
      LuriaProductCubeConditionalProbability v t
          (fun ω => ∀ u ∈ A, ω.1 u < t) = 0) := by
-- BODY
  classical
  refine ⟨?_, ?_⟩
  · intro v t A hvA ht0 ht1
    let S : Set (LuriaProductCube V) := {ω | ∀ u ∈ A, ω.1 u < t}
    have hS_meas : MeasurableSet S := by
      have hS_eq : S = ⋂ u ∈ A, {ω : LuriaProductCube V | ω.1 u < t} := by
        ext ω
        simp [S]
      rw [hS_eq]
      exact Finset.measurableSet_biInter A (fun u hu =>
        measurableSet_Iio.preimage (((measurable_pi_apply u).comp measurable_subtype_coe)))
    have hme : MeasurableEmbedding (Subtype.val : LuriaProductCube V → (V → ℝ)) := by
      let box : Set (V → ℝ) := {α : V → ℝ | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1}
      have hboxIcc :
          box = Set.Icc (fun _ : V => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
        ext α
        simp only [box, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
        constructor
        · intro h
          exact ⟨fun i => (h i).1, fun i => (h i).2⟩
        · rintro ⟨h0, h1⟩ i
          exact ⟨h0 i, h1 i⟩
      have hbox_meas : MeasurableSet box := by
        rw [hboxIcc]
        exact measurableSet_Icc
      change MeasurableEmbedding
        (Subtype.val : {α : V → ℝ // ∀ a : V, 0 ≤ α a ∧ α a ≤ 1} → (V → ℝ))
      exact MeasurableEmbedding.subtype_coe hbox_meas
    let R : V → Set ℝ :=
      fun u => if u ∈ A then Set.Ico (0 : ℝ) t else Set.Icc (0 : ℝ) 1
    have himage : Subtype.val '' S = Set.univ.pi R := by
      ext α
      constructor
      · rintro ⟨ω, hω, rfl⟩ i hi
        by_cases hiA : i ∈ A
        · have hi0 : 0 ≤ (ω : V → ℝ) i := (ω.2 i).1
          have hit : (ω : V → ℝ) i < t := hω i hiA
          change (ω : V → ℝ) i ∈ R i
          simpa [R, hiA] using ⟨hi0, hit⟩
        · change (ω : V → ℝ) i ∈ R i
          simpa [R, hiA] using (ω.2 i)
      · intro hα
        have hcube : ∀ a : V, 0 ≤ α a ∧ α a ≤ 1 := by
          intro a
          have ha := hα a (Set.mem_univ a)
          by_cases haA : a ∈ A
          · have hmem : α a ∈ Set.Ico (0 : ℝ) t := by
              simpa [R, haA] using ha
            exact ⟨hmem.1, le_trans (le_of_lt hmem.2) ht1⟩
          · exact (by simpa [R, haA] using ha : 0 ≤ α a ∧ α a ≤ 1)
        refine ⟨⟨α, hcube⟩, ?_, rfl⟩
        intro u hu
        have huR := hα u (Set.mem_univ u)
        have hmem : α u ∈ Set.Ico (0 : ℝ) t := by
          simpa [R, hu] using huR
        exact hmem.2
    have hmeasureS : (LuriaProductCubeMeasure (V := V)).real S = t ^ A.card := by
      rw [measureReal_def]
      rw [LuriaProductCubeMeasure]
      rw [hme.comap_apply]
      rw [himage]
      let box : Set (V → ℝ) := {α : V → ℝ | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1}
      have hboxIcc :
          box = Set.Icc (fun _ : V => (0 : ℝ)) (fun _ => (1 : ℝ)) := by
        ext α
        simp only [box, Set.mem_setOf_eq, Set.mem_Icc, Pi.le_def]
        constructor
        · intro h
          exact ⟨fun i => (h i).1, fun i => (h i).2⟩
        · rintro ⟨h0, h1⟩ i
          exact ⟨h0 i, h1 i⟩
      have hbox_meas : MeasurableSet box := by
        rw [hboxIcc]
        exact measurableSet_Icc
      change ((volume.restrict box) (Set.univ.pi R)).toReal = t ^ A.card
      rw [Measure.restrict_apply' hbox_meas]
      have hinter : Set.univ.pi R ∩ box = Set.univ.pi R := by
        ext α
        constructor
        · intro h
          exact h.1
        · intro h
          refine ⟨h, ?_⟩
          intro a
          have ha := h a (Set.mem_univ a)
          by_cases haA : a ∈ A
          · have hmem : α a ∈ Set.Ico (0 : ℝ) t := by
              simpa [R, haA] using ha
            exact ⟨hmem.1, le_trans (le_of_lt hmem.2) ht1⟩
          · exact (by simpa [R, haA] using ha : 0 ≤ α a ∧ α a ≤ 1)
      rw [hinter]
      rw [volume_pi_pi]
      rw [ENNReal.toReal_prod]
      have hprod : (∏ i : V, (volume (R i)).toReal) = t ^ A.card := by
        change ((Finset.univ : Finset V).prod fun i => (volume (R i)).toReal) =
          t ^ A.card
        calc
          ((Finset.univ : Finset V).prod fun i => (volume (R i)).toReal) =
              ((Finset.univ : Finset V).prod fun i => if i ∈ A then t else 1) := by
            apply Finset.prod_congr rfl
            intro i hi
            by_cases hiA : i ∈ A
            · simp [R, hiA, Real.volume_Ico, ht0]
            · simp [R, hiA, Real.volume_Icc]
          _ = (((Finset.univ : Finset V) ∩ A).prod fun i => t) := by
            rw [Finset.prod_ite_mem]
          _ = (A.prod fun i => t) := by
            congr 1
            ext i
            simp
          _ = t ^ A.card := by simp
      exact hprod
    unfold LuriaProductCubeConditionalProbability LuriaProductCubeConditionalExpectation
    simp only [ht0, ht1, true_and, ↓reduceDIte]
    calc
      _ = ∫ (ω : LuriaProductCube V),
          S.indicator (fun _ => (1 : ℝ)) ω ∂LuriaProductCubeMeasure := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun ω => by
          let upd : LuriaProductCube V :=
            ⟨Function.update (ω : V → ℝ) v t, by
              intro a
              by_cases ha : a = v
              · subst ha
                simp [Function.update, ht0, ht1]
              · simpa [Function.update, ha] using ω.2 a⟩
          have heq :
              ((fun ω : LuriaProductCube V => ∀ u ∈ A, ω.1 u < t) upd) ↔
                ω ∈ S := by
            constructor
            · intro h u hu
              have huv : u ≠ v := by
                intro huv
                subst huv
                exact hvA hu
              simpa [upd, S, Function.update, huv] using h u hu
            · intro h u hu
              have huv : u ≠ v := by
                intro huv
                subst huv
                exact hvA hu
              simpa [upd, S, Function.update, huv] using h u hu
          by_cases h :
              (fun a : LuriaProductCube V =>
                ∀ u ∈ A, Function.update (a : V → ℝ) v t u < t) ω
          · have hmemS : ω ∈ S := by
              apply heq.mp
              simpa [upd] using h
            rw [Set.indicator_of_mem hmemS]
            simp only [if_pos h]
          · have hnotS : ω ∉ S := by
              intro hmem
              apply h
              have hh := heq.mpr hmem
              simpa [upd] using hh
            rw [Set.indicator_of_notMem hnotS]
            simp only [if_neg h])
      _ = t ^ A.card := by
        change ∫ (ω : LuriaProductCube V),
          S.indicator (1 : LuriaProductCube V → ℝ) ω ∂LuriaProductCubeMeasure =
            t ^ A.card
        rw [integral_indicator_one hS_meas, hmeasureS]
  · intro v t A htout
    have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := by
      intro ht
      rcases htout with htneg | htone
      · exact (not_le_of_gt htneg) ht.1
      · exact (not_le_of_gt htone) ht.2
    simp [LuriaProductCubeConditionalProbability,
      LuriaProductCubeConditionalExpectation, hnot]

end EntropyMethodsFormalization
