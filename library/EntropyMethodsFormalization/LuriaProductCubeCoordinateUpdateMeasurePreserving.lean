import EntropyMethodsFormalization.LuriaProductCubeMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

universe u

open MeasureTheory

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaProductCubeCoordinateUpdateMeasurePreserving]
theorem LuriaProductCubeCoordinateUpdateMeasurePreserving {V : Type u}
    [Fintype V] [DecidableEq V] :
    ∀ v : V,
      Measure.map
        (fun p : Set.Icc (0 : ℝ) 1 × LuriaProductCube V =>
          ⟨Function.update p.2.1 v p.1.1, by
            intro a
            by_cases ha : a = v
            · subst ha
              have hp : 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 := p.1.2
              simpa [Function.update] using hp
            · simpa [Function.update, ha] using p.2.2 a⟩)
        ((Measure.comap Subtype.val
            ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))).prod
          (LuriaProductCubeMeasure (V := V))) =
        LuriaProductCubeMeasure (V := V) := by
-- BODY
  classical
  intro v
  let I := Set.Icc (0 : ℝ) 1
  let μI : Measure I := Measure.comap Subtype.val ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
  have hμI_univ : μI Set.univ = 1 := by
    dsimp [μI]
    have hme : MeasurableEmbedding (Subtype.val : I → ℝ) := by
      exact MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [hme.comap_apply]
    rw [Measure.restrict_apply' measurableSet_Icc]
    rw [Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) 1) = 1
    rw [Set.inter_self, Real.volume_Icc]
    norm_num
  haveI : IsProbabilityMeasure μI := ⟨hμI_univ⟩
  have hraw :
      Measure.map (fun p : I × (V → I) => Function.update p.2 v p.1)
        (μI.prod (Measure.pi fun _ : V => μI)) =
      Measure.pi (fun _ : V => μI) := by
    refine (Measure.pi_eq (μ := fun _ : V => μI) (μ' := Measure.map (fun p : I × (V → I) => Function.update p.2 v p.1) (μI.prod (Measure.pi fun _ : V => μI))) ?_).symm
    intro s hs
    rw [Measure.map_apply]
    · have hpre : (fun p : I × (V → I) => Function.update p.2 v p.1) ⁻¹' Set.pi Set.univ s =
          (s v) ×ˢ Set.pi Set.univ (Function.update s v Set.univ) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
        constructor
        · intro h
          constructor
          · simpa [Function.update] using h v
          · intro i
            by_cases hiv : i = v
            · subst hiv
              simp [Function.update]
            · simpa [Function.update, hiv] using h i
        · rintro ⟨hv, hrest⟩ i
          by_cases hiv : i = v
          · subst hiv
            simpa [Function.update] using hv
          · simpa [Function.update, hiv] using hrest i
      rw [hpre, Measure.prod_prod, Measure.pi_pi]
      have hfun :
          (fun i : V => μI (Function.update s v Set.univ i)) =
            Function.update (fun i : V => μI (s i)) v (μI Set.univ) := by
        funext i
        by_cases hiv : i = v
        · subst hiv
          simp [Function.update]
        · simp [Function.update, hiv]
      rw [hfun, Finset.prod_update_of_mem]
      · rw [hμI_univ, one_mul]
        rw [mul_comm]
        rw [← Finset.erase_eq]
        exact (Finset.prod_erase_mul (s := Finset.univ) (a := v)
          (f := fun i : V => μI (s i)) (by simp))
      · simp
    · exact measurable_pi_lambda _ fun i => by
        by_cases hiv : i = v
        · subst hiv
          simpa [Function.update]
            using (measurable_fst : Measurable (fun p : I × (V → I) => p.1))
        · simpa [Function.update, hiv]
            using ((measurable_pi_apply i).comp
              (measurable_snd : Measurable (fun p : I × (V → I) => p.2)))
    · exact MeasurableSet.univ_pi hs
  let toCube : (V → I) → LuriaProductCube V :=
    fun x => ⟨fun a => (x a : ℝ), fun a => (x a).2⟩
  let updCube : I × LuriaProductCube V → LuriaProductCube V :=
    fun p =>
      ⟨Function.update p.2.1 v p.1.1, by
        intro a
        by_cases ha : a = v
        · subst ha
          have hp : 0 ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ 1 := p.1.2
          simpa [Function.update] using hp
        · simpa [Function.update, ha] using p.2.2 a⟩
  have h_toCube_meas : Measurable toCube := by
    apply Measurable.subtype_mk
    exact measurable_pi_lambda _ fun a =>
      (measurable_subtype_coe : Measurable (fun x : I => (x : ℝ))).comp
        (measurable_pi_apply a)
  have h_updCube_meas : Measurable updCube := by
    apply Measurable.subtype_mk
    exact measurable_pi_lambda _ fun a => by
      by_cases hav : a = v
      · subst hav
        simpa [updCube, Function.update]
          using ((measurable_subtype_coe : Measurable (fun x : I => (x : ℝ))).comp
            (measurable_fst : Measurable (fun p : I × LuriaProductCube V => p.1)))
      · simpa [updCube, Function.update, hav]
          using ((measurable_pi_apply a).comp
            ((measurable_subtype_coe : Measurable (fun x : LuriaProductCube V => (x : V → ℝ))).comp
              (measurable_snd : Measurable (fun p : I × LuriaProductCube V => p.2))))
  have hcube : Measure.map toCube (Measure.pi fun _ : V => μI) =
      LuriaProductCubeMeasure (V := V) := by
    let box : Set (V → ℝ) := {α : V → ℝ | ∀ a : V, 0 ≤ α a ∧ α a ≤ 1}
    have hboxIcc :
        box = Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) 1) := by
      ext α
      simp only [box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_imp_iff,
        Set.mem_Icc]
    have hbox_meas : MeasurableSet box := by
      rw [hboxIcc]
      exact MeasurableSet.univ_pi fun _ => measurableSet_Icc
    have hmeCube : MeasurableEmbedding
        (Subtype.val : LuriaProductCube V → (V → ℝ)) := by
      dsimp [LuriaProductCube]
      exact MeasurableEmbedding.subtype_coe hbox_meas
    have hμI_map :
        Measure.map (Subtype.val : I → ℝ) μI =
          (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1) := by
      dsimp [μI, I]
      have hmeI : MeasurableEmbedding
          (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      rw [hmeI.map_comap]
      rw [Subtype.range_coe_subtype]
      exact Measure.restrict_restrict_of_subset (μ := (volume : Measure ℝ))
        (s := Set.Icc (0 : ℝ) 1) (t := Set.Icc (0 : ℝ) 1) (by intro x hx; exact hx)
    have hmap_coord :
        Measure.map (fun x : V → I => fun a : V => (x a : ℝ))
            (Measure.pi fun _ : V => μI) =
          Measure.pi (fun _ : V => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
      refine (Measure.pi_eq
        (μ := fun _ : V => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (μ' := Measure.map (fun x : V → I => fun a : V => (x a : ℝ))
          (Measure.pi fun _ : V => μI)) ?_).symm
      intro s hs
      rw [Measure.map_apply]
      · have hpre :
          (fun x : V → I => fun a : V => (x a : ℝ)) ⁻¹' Set.univ.pi s =
            Set.univ.pi (fun a : V => (Subtype.val : I → ℝ) ⁻¹' s a) := by
          ext x
          simp [Set.mem_pi]
        rw [hpre, Measure.pi_pi]
        simp_rw [← Measure.map_apply (measurable_subtype_coe :
          Measurable (fun x : I => (x : ℝ))) (hs _), hμI_map]
      · exact measurable_pi_lambda _ fun a =>
          (measurable_subtype_coe : Measurable (fun x : I => (x : ℝ))).comp
            (measurable_pi_apply a)
      · exact MeasurableSet.univ_pi hs
    have hvol_box :
        (volume : Measure (V → ℝ)).restrict box =
          Measure.pi (fun _ : V => (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)) := by
      rw [hboxIcc, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
    have hmap_ambient :
        Measure.map (fun x : V → I => fun a : V => (x a : ℝ))
            (Measure.pi fun _ : V => μI) =
          (volume : Measure (V → ℝ)).restrict box := by
      rw [hmap_coord, hvol_box]
    rw [← hmeCube.comap_map (Measure.map toCube (Measure.pi fun _ : V => μI))]
    rw [Measure.map_map (measurable_subtype_coe :
        Measurable (fun x : LuriaProductCube V => (x : V → ℝ))) h_toCube_meas]
    change Measure.comap Subtype.val
        (Measure.map (fun x : V → I => fun a : V => (x a : ℝ))
          (Measure.pi fun _ : V => μI)) =
      LuriaProductCubeMeasure (V := V)
    rw [hmap_ambient]
    rfl
  have hprod :
      Measure.map (fun p : I × (V → I) => (p.1, toCube p.2))
          (μI.prod (Measure.pi fun _ : V => μI)) =
        μI.prod (LuriaProductCubeMeasure (V := V)) := by
    rw [← hcube]
    simpa [Prod.map_map, Function.comp_def] using
      (Measure.map_prod_map μI (Measure.pi fun _ : V => μI)
        measurable_id h_toCube_meas).symm
  calc
    Measure.map updCube
        (μI.prod (LuriaProductCubeMeasure (V := V))) =
      Measure.map updCube
        (Measure.map (fun p : I × (V → I) => (p.1, toCube p.2))
          (μI.prod (Measure.pi fun _ : V => μI))) := by rw [hprod]
    _ = Measure.map toCube
        (Measure.map (fun p : I × (V → I) => Function.update p.2 v p.1)
          (μI.prod (Measure.pi fun _ : V => μI))) := by
      rw [Measure.map_map, Measure.map_map]
      · congr 1
        funext p
        apply Subtype.ext
        funext a
        by_cases hav : a = v
        · subst hav
          simp [updCube, toCube, Function.update]
        · simp [updCube, toCube, Function.update, hav]
      · exact h_toCube_meas
      · exact measurable_pi_lambda _ fun a => by
          by_cases hiv : a = v
          · subst hiv
            simpa [Function.update]
              using (measurable_fst : Measurable (fun p : I × (V → I) => p.1))
          · simpa [Function.update, hiv]
              using ((measurable_pi_apply a).comp
                (measurable_snd : Measurable (fun p : I × (V → I) => p.2)))
      · exact h_updCube_meas
      · fun_prop
    _ = Measure.map toCube (Measure.pi fun _ : V => μI) := by rw [hraw]
    _ = LuriaProductCubeMeasure (V := V) := hcube

end EntropyMethodsFormalization
