import EntropyMethodsFormalization.HypergraphDRegular
import EntropyMethodsFormalization.HypergraphKUniform
import EntropyMethodsFormalization.HypergraphPerfectMatchingCount
import EntropyMethodsFormalization.LuriaAvailableEdges
import EntropyMethodsFormalization.LuriaAvailableLogFinitePartition
import EntropyMethodsFormalization.LuriaCoordinateSupportTieFreeAvailableComparison
import EntropyMethodsFormalization.LuriaFixedMatchingCoordinateSupportExpectationComparison
import EntropyMethodsFormalization.LuriaOrderingSupportFinitePartition
import EntropyMethodsFormalization.LuriaPerfectMatchingCoordinateEncoding
import EntropyMethodsFormalization.LuriaPriorityExperimentFiniteTieUnionNull
import EntropyMethodsFormalization.LuriaPriorityExperimentFiniteLinearCombinationMono
import EntropyMethodsFormalization.LuriaPriorityExperiment
import EntropyMethodsFormalization.RandomisedChainRuleCoordinateSupports
import EntropyMethodsFormalization.UniformProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: LuriaCoordinateSupportAvailableBridge]
theorem LuriaCoordinateSupportAvailableBridge {V : Type*} [Fintype V]
    [DecidableEq V] (H : FiniteHypergraph V) (k d : ℕ)
    (huniform : HypergraphKUniform H k)
    (hkpos : 0 < k)
    (hregular : HypergraphDRegular H d)
    [DecidablePred (fun X : Finset (Finset V) => HypergraphPerfectMatching H X)]
    [Nonempty {X : Finset (Finset V) // HypergraphPerfectMatching H X}]
    (available :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        LuriaAvailableEdges H X)
    (experiment :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        LuriaPriorityExperiment H X k d huniform hregular (available X))
    (orderLaw : FiniteProbabilityLaw (V ≃ Fin (Fintype.card V)))
    (horderLaw :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        (experiment X).priorityOrderingLaw = orderLaw) :
    let uniformMatching :
        FiniteProbabilityLaw
          {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
      UniformProbabilityLaw
        {X : Finset (Finset V) // HypergraphPerfectMatching H X}
    Real.log (HypergraphPerfectMatchingCount H : ℝ) ≤
      (Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
        (fun X =>
          uniformMatching.mass X *
            (Finset.univ : Finset V).sum
              (fun v =>
                (experiment X).unconditionalExpectation
                  (fun ω =>
                    Real.log
                      ((available X).availableCount
                        ((experiment X).priority ω) v : ℝ)))) := by
-- BODY
  classical
  let encode :
      {X : Finset (Finset V) // HypergraphPerfectMatching H X} →
        V → Finset V :=
    fun X v => (available X).matchingEdge v
  have hencoding :
      Function.Injective encode ∧
        ((Finset.univ :
            Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).image
          encode).card = HypergraphPerfectMatchingCount H := by
    simpa [encode] using
      (LuriaPerfectMatchingCoordinateEncoding (H := H) (k := k)
        (huniform := huniform) (hkpos := hkpos) (available := available))
  have hencode_injective : Function.Injective encode := hencoding.1
  have hencode_card :
      ((Finset.univ :
          Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).image
        encode).card = HypergraphPerfectMatchingCount H := hencoding.2
  let matchingFinset :
      Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X} :=
    Finset.univ
  let Ximage : Finset (V → Finset V) := matchingFinset.image encode
  have hXimage_card : Ximage.card = HypergraphPerfectMatchingCount H := by
    simpa [Ximage, matchingFinset] using hencode_card
  letI : Nonempty {x // x ∈ Ximage} := by
    obtain ⟨X0⟩ :=
      (inferInstance :
        Nonempty {X : Finset (Finset V) // HypergraphPerfectMatching H X})
    exact ⟨⟨encode X0, by
      dsimp [Ximage, matchingFinset]
      exact Finset.mem_image.mpr ⟨X0, by simp, rfl⟩⟩⟩
  let support :
      (V ≃ Fin (Fintype.card V)) → (V → Finset V) → V → Finset (Finset V) :=
    fun ρ x v =>
      (matchingFinset.filter
        (fun Y =>
          ∀ u : V, (ρ u).val < (ρ v).val →
            encode Y u = x u)).image
        (fun Y => encode Y v)
  have hchain :
      Real.log (HypergraphPerfectMatchingCount H : ℝ) ≤
        ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ Ximage}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ Ximage}).mass x *
            (Finset.univ : Finset V).sum fun v =>
              Real.log ((support ρ x.1 v).card : ℝ))) := by
    have hraw := RandomisedChainRuleCoordinateSupports
      (X := Ximage) (orderLaw := orderLaw) (order := fun ρ => ρ)
      (available := support)
      (by
        intro ρ x v a hx
        constructor
        · intro ha
          dsimp [support, matchingFinset] at ha
          rcases Finset.mem_image.mp ha with ⟨Y, hY, hYa⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hY
          exact ⟨encode Y, by
            dsimp [Ximage, matchingFinset]
            exact Finset.mem_image.mpr ⟨Y, by simp, rfl⟩, hY, hYa⟩
        · rintro ⟨y, hy, hprev, hyi⟩
          dsimp [Ximage, matchingFinset] at hy
          rcases Finset.mem_image.mp hy with ⟨Y, _hY, hYeq⟩
          dsimp [support, matchingFinset]
          refine Finset.mem_image.mpr ?_
          refine ⟨Y, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            intro u hu
            calc
              encode Y u = y u := congrFun hYeq u
              _ = x u := hprev u hu
          · calc
              encode Y v = y v := congrFun hYeq v
              _ = a := hyi)
    simpa [hXimage_card] using hraw
  let encodedMatching :
      {X : Finset (Finset V) // HypergraphPerfectMatching H X} ≃
        {x // x ∈ Ximage} := {
    toFun X := ⟨encode X, by
      dsimp [Ximage, matchingFinset]
      exact Finset.mem_image.mpr ⟨X, by simp, rfl⟩⟩
    invFun x := Classical.choose (by
      have hx : x.1 ∈ Ximage := x.2
      dsimp [Ximage, matchingFinset] at hx
      rcases Finset.mem_image.mp hx with ⟨X, _hX, hX⟩
      exact ⟨X, hX⟩)
    left_inv X := by
      dsimp
      apply hencode_injective
      have hchosen : encode (Classical.choose (by
        have hx : encode X ∈ Ximage := by
          dsimp [Ximage, matchingFinset]
          exact Finset.mem_image.mpr ⟨X, by simp, rfl⟩
        dsimp [Ximage, matchingFinset] at hx
        rcases Finset.mem_image.mp hx with ⟨Y, _hY, hY⟩
        exact ⟨Y, hY⟩)) = encode X :=
        Classical.choose_spec (by
          have hx : encode X ∈ Ximage := by
            dsimp [Ximage, matchingFinset]
            exact Finset.mem_image.mpr ⟨X, by simp, rfl⟩
          dsimp [Ximage, matchingFinset] at hx
          rcases Finset.mem_image.mp hx with ⟨Y, _hY, hY⟩
          exact ⟨Y, hY⟩)
      exact hchosen
    right_inv x := by
      apply Subtype.ext
      exact Classical.choose_spec (by
        have hx : x.1 ∈ Ximage := x.2
        dsimp [Ximage, matchingFinset] at hx
        rcases Finset.mem_image.mp hx with ⟨X, _hX, hX⟩
        exact ⟨X, hX⟩) }
  have hencoded_mass :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
        (UniformProbabilityLaw {x // x ∈ Ximage}).mass (encodedMatching X) =
          (UniformProbabilityLaw
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X := by
    intro X
    have hcard_types :
        Fintype.card {x // x ∈ Ximage} =
          Fintype.card {X : Finset (Finset V) // HypergraphPerfectMatching H X} := by
      rw [Fintype.card_coe]
      dsimp [Ximage, matchingFinset]
      rw [Finset.card_image_of_injective _ hencode_injective, Finset.card_univ]
    simp [UniformProbabilityLaw, hcard_types]
  have hsum_image_to_matching :
      ∀ ρ : V ≃ Fin (Fintype.card V),
      ((Finset.univ : Finset {x // x ∈ Ximage}).sum fun x =>
          (UniformProbabilityLaw {x // x ∈ Ximage}).mass x *
          (Finset.univ : Finset V).sum fun v =>
            Real.log ((support ρ x.1 v).card : ℝ)) =
        ((Finset.univ :
            Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum fun X =>
          (UniformProbabilityLaw
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
          (Finset.univ : Finset V).sum fun v =>
            Real.log ((support ρ (encode X) v).card : ℝ)) := by
    intro ρ
    have h := Fintype.sum_equiv encodedMatching
      (fun X : {X : Finset (Finset V) // HypergraphPerfectMatching H X} =>
        (UniformProbabilityLaw
            {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
        (Finset.univ : Finset V).sum fun v =>
          Real.log ((support ρ (encode X) v).card : ℝ))
      (fun x : {x // x ∈ Ximage} =>
        (UniformProbabilityLaw {x // x ∈ Ximage}).mass x *
        (Finset.univ : Finset V).sum fun v =>
          Real.log ((support ρ x.1 v).card : ℝ))
      (fun X => by
        change
          (UniformProbabilityLaw
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
              (Finset.univ : Finset V).sum
                (fun v => Real.log ((support ρ (encode X) v).card : ℝ)) =
            (UniformProbabilityLaw {x // x ∈ Ximage}).mass (encodedMatching X) *
              (Finset.univ : Finset V).sum
                (fun v => Real.log ((support ρ (encode X) v).card : ℝ))
        rw [hencoded_mass X])
    exact h.symm
  have hfixed_matching_compare :
      ∀ X : {X : Finset (Finset V) // HypergraphPerfectMatching H X},
      ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
          orderLaw.mass ρ *
            (Finset.univ : Finset V).sum fun v =>
              Real.log ((support ρ (encode X) v).card : ℝ)) ≤
        (Finset.univ : Finset V).sum
          (fun v =>
            (experiment X).unconditionalExpectation
              (fun ω =>
                Real.log
                  ((available X).availableCount
                    ((experiment X).priority ω) v : ℝ))) := by
    intro X
    let coordinateSupport :
        (V ≃ Fin (Fintype.card V)) → V → Finset (Finset V) :=
      fun ρ v =>
        ((Finset.univ :
            Finset {Y : Finset (Finset V) // HypergraphPerfectMatching H Y}).filter
          (fun Y =>
            ∀ u : V, (ρ u).val < (ρ v).val →
              (available Y).matchingEdge u = (available X).matchingEdge u)).image
          (fun Y => (available Y).matchingEdge v)
    let F : (V ≃ Fin (Fintype.card V)) → ℝ :=
      fun ρ =>
        (Finset.univ : Finset V).sum fun v =>
          Real.log ((coordinateSupport ρ v).card : ℝ)
    have hsupport_eq : ∀ ρ v, support ρ (encode X) v = coordinateSupport ρ v := by
      intro ρ v
      rfl
    have hordering :
        ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
            orderLaw.mass ρ *
              (Finset.univ : Finset V).sum fun v =>
                Real.log ((support ρ (encode X) v).card : ℝ)) =
          (experiment X).unconditionalExpectation
            (fun ω => F ((experiment X).priorityOrdering ω)) := by
      calc
        ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
            orderLaw.mass ρ *
              (Finset.univ : Finset V).sum fun v =>
                Real.log ((support ρ (encode X) v).card : ℝ))
            =
          ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
            (experiment X).priorityOrderingLaw.mass ρ * F ρ) := by
              apply Finset.sum_congr rfl
              intro ρ hρ
              rw [horderLaw X]
        _ = (experiment X).unconditionalExpectation
            (fun ω => F ((experiment X).priorityOrdering ω)) := by
              exact ((experiment X).orderingExpectation_eq_orderLaw_sum F).symm
    have hcomparison :
        (experiment X).unconditionalExpectation
            (fun ω => F ((experiment X).priorityOrdering ω)) ≤
          (experiment X).unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) := by
      have h :=
        LuriaFixedMatchingCoordinateSupportExpectationComparison
          (V := V) (H := H) (X := X) (k := k) (d := d)
          (huniform := huniform) (hregular := hregular)
          available (experiment X)
      simpa [F, coordinateSupport] using h
    have havailable_sum_linear :
        (experiment X).unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) =
          (Finset.univ : Finset V).sum
            (fun v =>
              (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) := by
      rcases LuriaAvailableLogFinitePartition (V := V) (H := H) (X := X)
          (k := k) (d := d) (huniform := huniform) (hregular := hregular)
          (available X) (experiment X) with
        ⟨B, hBdec, hBfinite, hBiff, hBsum⟩
      let coeff : Finset (Finset V) → ℝ :=
        fun S => if S = ∅ then 0 else Real.log (S.card : ℝ)
      let rightCell :
          V → Finset (Finset V) → (experiment X).PrioritySample → Prop :=
        fun v S ω => B v S ω
      letI : ∀ v S, DecidablePred (rightCell v S) := hBdec
      have hpoint :
          ∀ (v : V) (ω : (experiment X).PrioritySample),
            Real.log
                ((available X).availableCount ((experiment X).priority ω) v : ℝ) =
              (Finset.univ : Finset (Finset (Finset V))).sum
                (fun S => coeff S * if B v S ω then (1 : ℝ) else 0) := by
        intro v ω
        by_cases hfirst :
            (available X).firstInMatchingEdge ((experiment X).priority ω) v
        · have hsingle := Finset.sum_eq_single
            ((available X).availableEdges ((experiment X).priority ω) v)
            (fun S _ hS => by
              have hnot : ¬ B v S ω := by
                intro hcell
                rcases (hBiff v S ω).mp hcell with hn | hf
                · exact hn.1 hfirst
                · exact hS hf.2.symm
              simp [hnot])
            (by simp)
            (s := (Finset.univ : Finset (Finset (Finset V))))
            (f := fun S => coeff S * if B v S ω then (1 : ℝ) else 0)
          have hcell :
              B v ((available X).availableEdges ((experiment X).priority ω) v) ω := by
            exact (hBiff v
              ((available X).availableEdges ((experiment X).priority ω) v) ω).mpr
              (Or.inr ⟨hfirst, rfl⟩)
          have hne :
              (available X).availableEdges ((experiment X).priority ω) v ≠ ∅ := by
            intro hEmpty
            have hmem := (available X).matchingEdge_available_of_first
              ((experiment X).priority ω) v hfirst
            simp [hEmpty] at hmem
          have hcount := (available X).availableCount_eq_card_of_first
            ((experiment X).priority ω) v hfirst
          rw [hsingle, hcount]
          simp [coeff, hcell, hne]
        · have hsingle := Finset.sum_eq_single (∅ : Finset (Finset V))
            (fun S _ hS => by
              have hnot : ¬ B v S ω := by
                intro hcell
                rcases (hBiff v S ω).mp hcell with hn | hf
                · exact hS hn.2
                · exact hfirst hf.1
              simp [hnot])
            (by simp)
            (s := (Finset.univ : Finset (Finset (Finset V))))
            (f := fun S => coeff S * if B v S ω then (1 : ℝ) else 0)
          have hcell : B v (∅ : Finset (Finset V)) ω := by
            exact (hBiff v ∅ ω).mpr (Or.inl ⟨hfirst, rfl⟩)
          have hcount := (available X).availableCount_eq_one_of_not_first
            ((experiment X).priority ω) v hfirst
          rw [hsingle, hcount]
          simp [coeff, hcell]
      let pairCoeff : V × Finset (Finset V) → ℝ :=
        fun p => coeff p.2
      let pairCell :
          V × Finset (Finset V) → (experiment X).PrioritySample → Prop :=
        fun p ω => B p.1 p.2 ω
      have hpairDec : ∀ p : V × Finset (Finset V), DecidablePred (pairCell p) := by
        intro p
        exact hBdec p.1 p.2
      letI : ∀ p : V × Finset (Finset V), DecidablePred (pairCell p) := hpairDec
      have hpairFinite :
          ∀ p : V × Finset (Finset V),
            (experiment X).eventFiniteComparison (pairCell p) := by
        intro p
        exact hBfinite p.1 p.2
      let pairEquiv :
          (V × Finset (Finset V)) ≃
            Fin (Fintype.card (V × Finset (Finset V))) :=
        Fintype.equivFin (V × Finset (Finset V))
      let pairCoeffFin : Fin (Fintype.card (V × Finset (Finset V))) → ℝ :=
        fun i => pairCoeff (pairEquiv.symm i)
      let pairCellFin :
          Fin (Fintype.card (V × Finset (Finset V))) →
            (experiment X).PrioritySample → Prop :=
        fun i => pairCell (pairEquiv.symm i)
      have hpairFinDec :
          ∀ i : Fin (Fintype.card (V × Finset (Finset V))),
            DecidablePred (pairCellFin i) := by
        intro i
        infer_instance
      letI :
          ∀ i : Fin (Fintype.card (V × Finset (Finset V))),
            DecidablePred (pairCellFin i) := hpairFinDec
      have hpairFinFinite :
          ∀ i : Fin (Fintype.card (V × Finset (Finset V))),
            (experiment X).eventFiniteComparison (pairCellFin i) := by
        intro i
        exact hpairFinite (pairEquiv.symm i)
      have hpair_sum_to_fin :
          ∀ ω : (experiment X).PrioritySample,
            (Finset.univ : Finset (V × Finset (Finset V))).sum
                (fun p => pairCoeff p * if pairCell p ω then (1 : ℝ) else 0) =
              (Finset.univ :
                  Finset (Fin (Fintype.card (V × Finset (Finset V))))).sum
                (fun i => pairCoeffFin i *
                  if pairCellFin i ω then (1 : ℝ) else 0) := by
        intro ω
        exact Fintype.sum_equiv pairEquiv
          (fun p => pairCoeff p * if pairCell p ω then (1 : ℝ) else 0)
          (fun i => pairCoeffFin i * if pairCellFin i ω then (1 : ℝ) else 0)
          (fun p => by simp [pairCoeffFin, pairCellFin])
      have hpair_expect_from_fin :
          (Finset.univ :
              Finset (Fin (Fintype.card (V × Finset (Finset V))))).sum
            (fun i =>
              pairCoeffFin i *
                (experiment X).unconditionalExpectation
                  (fun ω => if pairCellFin i ω then (1 : ℝ) else 0)) =
          (Finset.univ : Finset (V × Finset (Finset V))).sum
            (fun p =>
              pairCoeff p *
                (experiment X).unconditionalExpectation
                  (fun ω => if pairCell p ω then (1 : ℝ) else 0)) := by
        have h := Fintype.sum_equiv pairEquiv
          (fun p =>
            pairCoeff p *
              (experiment X).unconditionalExpectation
                (fun ω => if pairCell p ω then (1 : ℝ) else 0))
          (fun i =>
            pairCoeffFin i *
              (experiment X).unconditionalExpectation
                (fun ω => if pairCellFin i ω then (1 : ℝ) else 0))
          (fun p => by simp [pairCoeffFin, pairCellFin])
        exact h.symm
      have hleft_repr :
          ∀ ω : (experiment X).PrioritySample,
            (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ)) =
              (Finset.univ : Finset (V × Finset (Finset V))).sum
                (fun p => pairCoeff p *
                  if pairCell p ω then (1 : ℝ) else 0) := by
        intro ω
        calc
          (Finset.univ : Finset V).sum
              (fun v =>
                Real.log
                  ((available X).availableCount
                    ((experiment X).priority ω) v : ℝ))
              =
            (Finset.univ : Finset V).sum
              (fun v =>
                (Finset.univ : Finset (Finset (Finset V))).sum
                  (fun S => coeff S * if B v S ω then (1 : ℝ) else 0)) := by
                apply Finset.sum_congr rfl
                intro v hv
                exact hpoint v ω
          _ =
            (Finset.univ : Finset (V × Finset (Finset V))).sum
              (fun p => pairCoeff p *
                if pairCell p ω then (1 : ℝ) else 0) := by
                have hprod := (Finset.sum_product'
                  (s := (Finset.univ : Finset V))
                  (t := (Finset.univ : Finset (Finset (Finset V))))
                  (f := fun v S => coeff S * if B v S ω then (1 : ℝ) else 0)).symm
                simpa [pairCoeff, pairCell] using hprod
      have hleft_expect :
          (experiment X).unconditionalExpectation
              (fun ω =>
                (Finset.univ : Finset V).sum
                  (fun v =>
                    Real.log
                      ((available X).availableCount
                        ((experiment X).priority ω) v : ℝ))) =
            (Finset.univ : Finset (V × Finset (Finset V))).sum
              (fun p =>
                pairCoeff p *
                  (experiment X).unconditionalExpectation
                    (fun ω => if pairCell p ω then (1 : ℝ) else 0)) := by
        calc
          (experiment X).unconditionalExpectation
              (fun ω =>
                (Finset.univ : Finset V).sum
                  (fun v =>
                    Real.log
                      ((available X).availableCount
                        ((experiment X).priority ω) v : ℝ))) =
            (experiment X).unconditionalExpectation
              (fun ω =>
                (Finset.univ : Finset (V × Finset (Finset V))).sum
                  (fun p => pairCoeff p *
                    if pairCell p ω then (1 : ℝ) else 0)) := by
                congr
                funext ω
                exact hleft_repr ω
          _ =
            (experiment X).unconditionalExpectation
              (fun ω =>
                (Finset.univ :
                    Finset (Fin (Fintype.card (V × Finset (Finset V))))).sum
                  (fun i => pairCoeffFin i *
                    if pairCellFin i ω then (1 : ℝ) else 0)) := by
                congr
                funext ω
                exact hpair_sum_to_fin ω
          _ =
            (Finset.univ :
                Finset (Fin (Fintype.card (V × Finset (Finset V))))).sum
              (fun p =>
                pairCoeffFin p *
                  (experiment X).unconditionalExpectation
                    (fun ω => if pairCellFin p ω then (1 : ℝ) else 0)) := by
                exact (experiment X).unconditionalExpectation_finite_linear_combination
                  (Fin (Fintype.card (V × Finset (Finset V))))
                  pairCoeffFin pairCellFin hpairFinFinite
          _ =
            (Finset.univ : Finset (V × Finset (Finset V))).sum
              (fun p =>
                pairCoeff p *
                  (experiment X).unconditionalExpectation
                    (fun ω => if pairCell p ω then (1 : ℝ) else 0)) := by
                exact hpair_expect_from_fin
      have hright_vertex :
          ∀ v : V,
            (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ)) =
              (Finset.univ : Finset (Finset (Finset V))).sum
                (fun S =>
                          coeff S *
                            (experiment X).unconditionalExpectation
                              (fun ω => if rightCell v S ω then (1 : ℝ) else 0)) := by
        intro v
        let cellV : Finset (Finset V) → (experiment X).PrioritySample → Prop :=
          fun S ω => B v S ω
        have hcellVDec : ∀ S : Finset (Finset V), DecidablePred (cellV S) := by
          intro S
          exact hBdec v S
        letI : ∀ S : Finset (Finset V), DecidablePred (cellV S) := hcellVDec
        have hcellVFinite :
            ∀ S : Finset (Finset V),
              (experiment X).eventFiniteComparison (cellV S) := by
          intro S
          exact hBfinite v S
        let setEquiv :
            Finset (Finset V) ≃ Fin (Fintype.card (Finset (Finset V))) :=
          Fintype.equivFin (Finset (Finset V))
        let coeffFin : Fin (Fintype.card (Finset (Finset V))) → ℝ :=
          fun i => coeff (setEquiv.symm i)
        let cellVFin :
            Fin (Fintype.card (Finset (Finset V))) →
              (experiment X).PrioritySample → Prop :=
                  fun i ω => rightCell v (setEquiv.symm i) ω
        have hcellVFinDec :
            ∀ i : Fin (Fintype.card (Finset (Finset V))),
              DecidablePred (cellVFin i) := by
          intro i
          infer_instance
        letI :
            ∀ i : Fin (Fintype.card (Finset (Finset V))),
              DecidablePred (cellVFin i) := hcellVFinDec
        have hcellVFinFinite :
            ∀ i : Fin (Fintype.card (Finset (Finset V))),
              (experiment X).eventFiniteComparison (cellVFin i) := by
          intro i
          exact hBfinite v (setEquiv.symm i)
        have hcell_sum_to_fin :
            ∀ ω : (experiment X).PrioritySample,
              (Finset.univ : Finset (Finset (Finset V))).sum
                  (fun S => coeff S * if cellV S ω then (1 : ℝ) else 0) =
                (Finset.univ :
                    Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                  (fun i => coeffFin i *
                    if cellVFin i ω then (1 : ℝ) else 0) := by
          intro ω
          exact Fintype.sum_equiv setEquiv
            (fun S => coeff S * if cellV S ω then (1 : ℝ) else 0)
            (fun i => coeffFin i * if cellVFin i ω then (1 : ℝ) else 0)
            (fun S => by simp [coeffFin, cellVFin, cellV, rightCell])
        have hcell_expect_from_fin :
            (Finset.univ :
                Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i =>
                coeffFin i *
                  (experiment X).unconditionalExpectation
                    (fun ω => if cellVFin i ω then (1 : ℝ) else 0)) =
            (Finset.univ : Finset (Finset (Finset V))).sum
              (fun S =>
                coeff S *
                  (experiment X).unconditionalExpectation
                            (fun ω => if rightCell v S ω then (1 : ℝ) else 0)) := by
          have h := Fintype.sum_equiv setEquiv
            (fun S =>
              coeff S *
                (experiment X).unconditionalExpectation
                          (fun ω => if rightCell v S ω then (1 : ℝ) else 0))
            (fun i =>
              coeffFin i *
                (experiment X).unconditionalExpectation
                  (fun ω => if cellVFin i ω then (1 : ℝ) else 0))
                    (fun S => by simp [coeffFin, cellVFin, rightCell])
          exact h.symm
        have hcell_expect_linear_fin :
            (experiment X).unconditionalExpectation
                (fun ω =>
                  (Finset.univ :
                      Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                    (fun i => coeffFin i *
                      if cellVFin i ω then (1 : ℝ) else 0)) =
              (Finset.univ :
                  Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                (fun i =>
                  coeffFin i *
                    (experiment X).unconditionalExpectation
                      (fun ω => if cellVFin i ω then (1 : ℝ) else 0)) := by
          exact (experiment X).unconditionalExpectation_finite_linear_combination
            (Fin (Fintype.card (Finset (Finset V))))
            coeffFin cellVFin hcellVFinFinite
        have hlog_to_cell :
            (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ)) =
              (experiment X).unconditionalExpectation
                (fun ω =>
                  (Finset.univ : Finset (Finset (Finset V))).sum
                    (fun S => coeff S * if cellV S ω then (1 : ℝ) else 0)) := by
          congr
          funext ω
          simpa [cellV] using hpoint v ω
        have hcell_to_fin_expect :
            (experiment X).unconditionalExpectation
                (fun ω =>
                  (Finset.univ : Finset (Finset (Finset V))).sum
                    (fun S => coeff S * if cellV S ω then (1 : ℝ) else 0)) =
              (experiment X).unconditionalExpectation
                (fun ω =>
                  (Finset.univ :
                      Finset (Fin (Fintype.card (Finset (Finset V))))).sum
                    (fun i => coeffFin i *
                      if cellVFin i ω then (1 : ℝ) else 0)) := by
          congr
          funext ω
          exact hcell_sum_to_fin ω
        have hfin_to_right :
            (Finset.univ :
                Finset (Fin (Fintype.card (Finset (Finset V))))).sum
              (fun i =>
                coeffFin i *
                  (experiment X).unconditionalExpectation
                    (fun ω => if cellVFin i ω then (1 : ℝ) else 0)) =
            (Finset.univ : Finset (Finset (Finset V))).sum
              (fun S =>
                coeff S *
                    (experiment X).unconditionalExpectation
                    (fun ω => if rightCell v S ω then (1 : ℝ) else 0)) := by
          exact hcell_expect_from_fin
        refine (hlog_to_cell.trans
          (hcell_to_fin_expect.trans
            (hcell_expect_linear_fin.trans hfin_to_right))).trans ?_
        apply Finset.sum_congr rfl
        intro S hS
        congr 1
        congr 1
        funext ω
        by_cases h : rightCell v S ω
        · simp [rightCell, h]
        · simp [rightCell, h]
      calc
        (experiment X).unconditionalExpectation
            (fun ω =>
              (Finset.univ : Finset V).sum
                (fun v =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ)))
            =
          (Finset.univ : Finset (V × Finset (Finset V))).sum
            (fun p =>
              pairCoeff p *
                (experiment X).unconditionalExpectation
                  (fun ω => if pairCell p ω then (1 : ℝ) else 0)) := hleft_expect
        _ =
          (Finset.univ : Finset V).sum
            (fun v =>
              (Finset.univ : Finset (Finset (Finset V))).sum
                (fun S =>
                          coeff S *
                            (experiment X).unconditionalExpectation
                              (fun ω => if rightCell v S ω then (1 : ℝ) else 0))) := by
              have hprod := Finset.sum_product'
                (s := (Finset.univ : Finset V))
                (t := (Finset.univ : Finset (Finset (Finset V))))
                (f := fun v S =>
                  coeff S *
                    (experiment X).unconditionalExpectation
                      (fun ω => if pairCell (v, S) ω then (1 : ℝ) else 0))
              calc
                (Finset.univ : Finset (V × Finset (Finset V))).sum
                    (fun p =>
                      pairCoeff p *
                        (experiment X).unconditionalExpectation
                          (fun ω => if pairCell p ω then (1 : ℝ) else 0)) =
                  (Finset.univ : Finset V).sum
                    (fun v =>
                      (Finset.univ : Finset (Finset (Finset V))).sum
                        (fun S =>
                          coeff S *
                            (experiment X).unconditionalExpectation
                              (fun ω =>
                                if pairCell (v, S) ω then (1 : ℝ) else 0))) := by
                    simpa [pairCoeff] using hprod
                _ =
                  (Finset.univ : Finset V).sum
                    (fun v =>
                      (Finset.univ : Finset (Finset (Finset V))).sum
                        (fun S =>
                                  coeff S *
                                    (experiment X).unconditionalExpectation
                                      (fun ω => if rightCell v S ω then (1 : ℝ) else 0))) := by
                    apply Finset.sum_congr rfl
                    intro v hv
                    apply Finset.sum_congr rfl
                    intro S hS
                    congr 1
                    congr 1
                    funext ω
                    simp [pairCell, rightCell]
        _ =
          (Finset.univ : Finset V).sum
            (fun v =>
              (experiment X).unconditionalExpectation
                (fun ω =>
                  Real.log
                    ((available X).availableCount
                      ((experiment X).priority ω) v : ℝ))) := by
              apply Finset.sum_congr rfl
              intro v hv
              exact (hright_vertex v).symm
    calc
      ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
          orderLaw.mass ρ *
            (Finset.univ : Finset V).sum fun v =>
              Real.log ((support ρ (encode X) v).card : ℝ)) =
        (experiment X).unconditionalExpectation
          (fun ω => F ((experiment X).priorityOrdering ω)) := hordering
      _ ≤
        (Finset.univ : Finset V).sum
          (fun v =>
            (experiment X).unconditionalExpectation
              (fun ω =>
                Real.log
                  ((available X).availableCount
                    ((experiment X).priority ω) v : ℝ))) :=
        hcomparison.trans_eq havailable_sum_linear
  have hweighted_compare :
      ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ Ximage}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ Ximage}).mass x *
            (Finset.univ : Finset V).sum fun v =>
              Real.log ((support ρ x.1 v).card : ℝ))) ≤
        (Finset.univ :
            Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X =>
            (UniformProbabilityLaw
                {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
              (Finset.univ : Finset V).sum
                (fun v =>
                  (experiment X).unconditionalExpectation
                    (fun ω =>
                      Real.log
                        ((available X).availableCount
                          ((experiment X).priority ω) v : ℝ)))) := by
    calc
      ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
          orderLaw.mass ρ *
          ((Finset.univ : Finset {x // x ∈ Ximage}).sum fun x =>
            (UniformProbabilityLaw {x // x ∈ Ximage}).mass x *
            (Finset.univ : Finset V).sum fun v =>
              Real.log ((support ρ x.1 v).card : ℝ)))
          =
        ((Finset.univ :
            Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum fun X =>
          (UniformProbabilityLaw
              {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
          ((Finset.univ : Finset (V ≃ Fin (Fintype.card V))).sum fun ρ =>
            orderLaw.mass ρ *
              (Finset.univ : Finset V).sum fun v =>
                Real.log ((support ρ (encode X) v).card : ℝ))) := by
            simp_rw [hsum_image_to_matching]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro X hX
            apply Finset.sum_congr rfl
            intro ρ hρ
            apply Finset.sum_congr rfl
            intro v hv
            ring
      _ ≤
        (Finset.univ :
            Finset {X : Finset (Finset V) // HypergraphPerfectMatching H X}).sum
          (fun X =>
            (UniformProbabilityLaw
                {X : Finset (Finset V) // HypergraphPerfectMatching H X}).mass X *
              (Finset.univ : Finset V).sum
                (fun v =>
                  (experiment X).unconditionalExpectation
                    (fun ω =>
                      Real.log
                        ((available X).availableCount
                          ((experiment X).priority ω) v : ℝ)))) := by
            refine Finset.sum_le_sum ?_
            intro X hX
            exact mul_le_mul_of_nonneg_left
              (hfixed_matching_compare X)
              ((UniformProbabilityLaw
                {X : Finset (Finset V) // HypergraphPerfectMatching H X}).nonneg X)
  simpa using le_trans hchain hweighted_compare

end EntropyMethodsFormalization
