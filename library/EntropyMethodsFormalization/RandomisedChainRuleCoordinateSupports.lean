import EntropyMethodsFormalization.ConditionalEntropyRangeBound
import EntropyMethodsFormalization.EntropyChainRule
import EntropyMethodsFormalization.EntropyChainRuleFixedOrder
import EntropyMethodsFormalization.EntropyDeterministicMap
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.EntropyRangeBound
import EntropyMethodsFormalization.FinitePiProductLaw
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.UniformProbabilityLaw

namespace EntropyMethodsFormalization

-- [TABLET NODE: RandomisedChainRuleCoordinateSupports]
theorem RandomisedChainRuleCoordinateSupports {A I : Type*} [Fintype A]
    [DecidableEq A]
    [Fintype I] [DecidableEq I] {Ω : Type*} [Fintype Ω]
    (X : Finset (I → A)) [Nonempty {x // x ∈ X}]
    (orderLaw : FiniteProbabilityLaw Ω)
    (order : Ω → I ≃ Fin (Fintype.card I))
    (available : Ω → (I → A) → I → Finset A) :
    (∀ (ω : Ω) (x : I → A) (i : I) (a : A), x ∈ X →
      (a ∈ available ω x i ↔
        ∃ y : I → A,
          y ∈ X ∧
          (∀ j : I, ((order ω) j).val < ((order ω) i).val → y j = x j) ∧
          y i = a)) →
    let uniformX : FiniteProbabilityLaw {x // x ∈ X} :=
      UniformProbabilityLaw {x // x ∈ X}
    Real.log (X.card : ℝ) ≤
      ((Finset.univ : Finset Ω).sum fun ρ =>
        orderLaw.mass ρ *
        ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
          uniformX.mass x *
          (Finset.univ : Finset I).sum fun i =>
            Real.log ((available ρ x.1 i).card : ℝ))) := by
-- BODY
  classical
  intro havailable
  let uniformX : FiniteProbabilityLaw {x // x ∈ X} :=
    UniformProbabilityLaw {x // x ∈ X}
  let ambientLaw : FiniteProbabilityLaw (I → A) :=
    FinitePushforward uniformX (fun x : {x // x ∈ X} => x.1)
  have h_subtype_card : Fintype.card {x // x ∈ X} = X.card := by
    simp
  have h_ambient_entropy :
      FiniteEntropy ambientLaw = Real.log (X.card : ℝ) := by
    let x0 : {x // x ∈ X} := Classical.choice inferInstance
    let retract : (I → A) → {x // x ∈ X} := fun z =>
      if hz : z ∈ X then ⟨z, hz⟩ else x0
    have h_left_inverse :
        ∀ x : {x // x ∈ X}, uniformX.mass x ≠ 0 →
          retract x.1 = x := by
      intro x _hx
      dsimp [retract]
      simp [x.2]
    have hdet :
        FiniteEntropy uniformX = FiniteEntropy ambientLaw := by
      exact (EntropyDeterministicMap uniformX
        (fun x : {x // x ∈ X} => x.1)).2 retract h_left_inverse
    have huniform_entropy :
        FiniteEntropy uniformX =
          Real.log (Fintype.card {x // x ∈ X} : ℝ) := by
      exact (EntropyRangeBound uniformX).2.2.mpr (by
        intro x
        rfl)
    calc
      FiniteEntropy ambientLaw = FiniteEntropy uniformX := hdet.symm
      _ = Real.log (Fintype.card {x // x ∈ X} : ℝ) := huniform_entropy
      _ = Real.log (X.card : ℝ) := by rw [h_subtype_card]
  have h_fixed_order_chain :
      ∀ ρ : Ω,
        let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
          FinitePushforward ambientLaw
            (fun x : I → A => fun a : Fin (Fintype.card I) =>
              x ((order ρ).symm a));
        FiniteEntropy reindexedLaw =
          (Finset.univ : Finset (Fin (Fintype.card I))).sum (fun a =>
            FiniteConditionalEntropy
              (FinitePushforward reindexedLaw
                (fun y =>
                  (y a,
                    fun b : Fin a.val =>
                      y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := by
    intro ρ
    exact EntropyChainRuleFixedOrder
      (p := FinitePushforward ambientLaw
        (fun x : I → A => fun a : Fin (Fintype.card I) =>
          x ((order ρ).symm a)))
  have h_reindexed_entropy :
      ∀ ρ : Ω,
        FiniteEntropy
          (FinitePushforward ambientLaw
            (fun x : I → A => fun a : Fin (Fintype.card I) =>
              x ((order ρ).symm a))) =
          Real.log (X.card : ℝ) := by
    intro ρ
    let eρ : (I → A) ≃ (Fin (Fintype.card I) → A) :=
      Equiv.piCongrLeft' (fun _ : I => A) (order ρ)
    have heq_push :
        FinitePushforward ambientLaw
            (fun x : I → A => fun a : Fin (Fintype.card I) =>
              x ((order ρ).symm a)) =
          FinitePushforward ambientLaw eρ := by
      rfl
    have hdet :
        FiniteEntropy ambientLaw =
          FiniteEntropy (FinitePushforward ambientLaw eρ) := by
      exact (EntropyDeterministicMap ambientLaw eρ).2 eρ.symm (by
        intro x _hx
        exact eρ.left_inv x)
    rw [heq_push, ← hdet, h_ambient_entropy]
  have h_positive_prefix_has_representative :
      ∀ (ρ : Ω) (a : Fin (Fintype.card I)) (t : Fin a.val → A),
        (FiniteMarginalRight
          (FinitePushforward
            (FinitePushforward ambientLaw
              (fun x : I → A => fun b : Fin (Fintype.card I) =>
                x ((order ρ).symm b)))
            (fun y =>
              (y a,
                fun b : Fin a.val =>
                  y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))).mass t ≠ 0 →
        ∃ x : {x // x ∈ X},
          ∀ b : Fin a.val,
            x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) = t b := by
    intro ρ a t hm
    let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
      FinitePushforward ambientLaw
        (fun x : I → A => fun b : Fin (Fintype.card I) =>
          x ((order ρ).symm b))
    let pairLaw : FiniteProbabilityLaw (A × (Fin a.val → A)) :=
      FinitePushforward reindexedLaw
        (fun y =>
          (y a,
            fun b : Fin a.val =>
              y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))
    have hm' : (FiniteMarginalRight pairLaw).mass t ≠ 0 := by
      simpa [pairLaw, reindexedLaw] using hm
    have hmarg_exists :
        ∃ st : A × (Fin a.val → A), Prod.snd st = t ∧ pairLaw.mass st ≠ 0 := by
      by_contra hno
      apply hm'
      unfold FiniteMarginalRight FinitePushforward
      dsimp
      apply Finset.sum_eq_zero
      intro st hst
      by_contra hmass
      have hst' := hst
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hst'
      exact hno ⟨st, hst', hmass⟩
    obtain ⟨st, hst_snd, hst_mass⟩ := hmarg_exists
    have hpair_exists :
        ∃ y : Fin (Fintype.card I) → A,
          (y a,
              fun b : Fin a.val =>
                y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) = st ∧
            reindexedLaw.mass y ≠ 0 := by
      by_contra hno
      apply hst_mass
      dsimp [pairLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro y hy
      by_contra hmass
      have hy' := hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      exact hno ⟨y, hy', hmass⟩
    obtain ⟨y, hy_pair, hy_mass⟩ := hpair_exists
    have hreindexed_exists :
        ∃ z : I → A,
          (fun b : Fin (Fintype.card I) => z ((order ρ).symm b)) = y ∧
            ambientLaw.mass z ≠ 0 := by
      by_contra hno
      apply hy_mass
      dsimp [reindexedLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro z hz
      by_contra hmass
      have hz' := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      exact hno ⟨z, hz', hmass⟩
    obtain ⟨z, hz_reindex, hz_mass⟩ := hreindexed_exists
    have hambient_exists :
        ∃ x : {x // x ∈ X}, x.1 = z ∧ uniformX.mass x ≠ 0 := by
      by_contra hno
      apply hz_mass
      dsimp [ambientLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro x hx
      by_contra hmass
      have hx' := hx
      simp only [Finset.mem_filter] at hx'
      exact hno ⟨x, hx'.2, hmass⟩
    obtain ⟨x, hx_subtype, _hx_mass⟩ := hambient_exists
    refine ⟨x, ?_⟩
    intro b
    have hpair_prefix :
        (fun c : Fin a.val => y ⟨c.val, Nat.lt_trans c.isLt a.isLt⟩) = t := by
      have hsnd : (st.1, t) = st := by
        exact Prod.ext rfl hst_snd.symm
      have hy_pair' :
          (y a,
            fun c : Fin a.val =>
              y ⟨c.val, Nat.lt_trans c.isLt a.isLt⟩) = (st.1, t) := by
        exact hy_pair.trans hsnd.symm
      exact congrArg Prod.snd hy_pair'
    have hz_at :
        z ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) =
          y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩ := by
      exact congrFun hz_reindex ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩
    have hx_at :
        x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) =
          z ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) := by
      exact congrFun hx_subtype ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)
    calc
      x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)
          = z ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) := hx_at
      _ = y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩ := hz_at
      _ = t b := congrFun hpair_prefix b
  have h_conditional_support_available :
      ∀ (ρ : Ω) (a : Fin (Fintype.card I)) (t : Fin a.val → A) (s : A),
        (FiniteMarginalRight
          (FinitePushforward
            (FinitePushforward ambientLaw
              (fun x : I → A => fun b : Fin (Fintype.card I) =>
                x ((order ρ).symm b)))
            (fun y =>
              (y a,
                fun b : Fin a.val =>
                  y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))).mass t ≠ 0 →
        FiniteConditionalMass
          (FinitePushforward
            (FinitePushforward ambientLaw
              (fun x : I → A => fun b : Fin (Fintype.card I) =>
                x ((order ρ).symm b)))
            (fun y =>
              (y a,
                fun b : Fin a.val =>
                  y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))) t s ≠ 0 →
        ∀ x : {x // x ∈ X},
          (∀ b : Fin a.val,
            x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) = t b) →
          s ∈ available ρ x.1 ((order ρ).symm a) := by
    intro ρ a t s hm hcond x hx_prefix
    let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
      FinitePushforward ambientLaw
        (fun x : I → A => fun b : Fin (Fintype.card I) =>
          x ((order ρ).symm b))
    let pairLaw : FiniteProbabilityLaw (A × (Fin a.val → A)) :=
      FinitePushforward reindexedLaw
        (fun y =>
          (y a,
            fun b : Fin a.val =>
              y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))
    have hm' : (FiniteMarginalRight pairLaw).mass t ≠ 0 := by
      simpa [pairLaw, reindexedLaw] using hm
    have hpair_mass : pairLaw.mass (s, t) ≠ 0 := by
      by_contra hzero
      apply hcond
      simp [FiniteConditionalMass, pairLaw, reindexedLaw, hm', hzero]
    have hpair_exists :
        ∃ y : Fin (Fintype.card I) → A,
          (y a,
              fun b : Fin a.val =>
                y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) = (s, t) ∧
            reindexedLaw.mass y ≠ 0 := by
      by_contra hno
      apply hpair_mass
      dsimp [pairLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro y hy
      by_contra hmass
      have hy' := hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy'
      exact hno ⟨y, hy', hmass⟩
    obtain ⟨y, hy_pair, hy_mass⟩ := hpair_exists
    have hreindexed_exists :
        ∃ z : I → A,
          (fun b : Fin (Fintype.card I) => z ((order ρ).symm b)) = y ∧
            ambientLaw.mass z ≠ 0 := by
      by_contra hno
      apply hy_mass
      dsimp [reindexedLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro z hz
      by_contra hmass
      have hz' := hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz'
      exact hno ⟨z, hz', hmass⟩
    obtain ⟨z, hz_reindex, hz_mass⟩ := hreindexed_exists
    have hambient_exists :
        ∃ w : {x // x ∈ X}, w.1 = z ∧ uniformX.mass w ≠ 0 := by
      by_contra hno
      apply hz_mass
      dsimp [ambientLaw, FinitePushforward]
      apply Finset.sum_eq_zero
      intro w hw
      by_contra hmass
      have hw' := hw
      simp only [Finset.mem_filter] at hw'
      exact hno ⟨w, hw'.2, hmass⟩
    obtain ⟨w, hw_subtype, _hw_mass⟩ := hambient_exists
    have hy_a : y a = s := congrArg Prod.fst hy_pair
    have hw_i : w.1 ((order ρ).symm a) = s := by
      have hz_a : z ((order ρ).symm a) = y a := congrFun hz_reindex a
      have hw_z : w.1 ((order ρ).symm a) = z ((order ρ).symm a) :=
        congrFun hw_subtype ((order ρ).symm a)
      exact hw_z.trans (hz_a.trans hy_a)
    rw [← hw_i]
    rw [havailable ρ x.1 ((order ρ).symm a) (w.1 ((order ρ).symm a)) x.2]
    refine ⟨w.1, w.2, ?_, rfl⟩
    intro j hj
    have hj' : ((order ρ) j).val < a.val := by
      have horder_i : (order ρ) ((order ρ).symm a) = a :=
        (order ρ).apply_symm_apply a
      simpa [horder_i] using hj
    have hj_eq :
        (order ρ).symm
            ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩ = j := by
      exact (order ρ).symm_apply_apply j
    have hw_prefix :
        w.1 ((order ρ).symm
            ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) =
          t ⟨((order ρ) j).val, hj'⟩ := by
      have hz_prefix :
          z ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) =
            y ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩ :=
        congrFun hz_reindex ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩
      have hw_z :
          w.1 ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) =
            z ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) :=
        congrFun hw_subtype
          ((order ρ).symm ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩)
      have hpair_prefix :
          (fun c : Fin a.val => y ⟨c.val, Nat.lt_trans c.isLt a.isLt⟩) = t :=
        congrArg Prod.snd hy_pair
      exact hw_z.trans (hz_prefix.trans
        (congrFun hpair_prefix ⟨((order ρ) j).val, hj'⟩))
    have hxj :
        x.1 ((order ρ).symm
            ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) =
          t ⟨((order ρ) j).val, hj'⟩ :=
      hx_prefix ⟨((order ρ) j).val, hj'⟩
    calc
      w.1 j =
          w.1 ((order ρ).symm
            ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) := by rw [hj_eq]
      _ = t ⟨((order ρ) j).val, hj'⟩ := hw_prefix
      _ = x.1 ((order ρ).symm
            ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) := hxj.symm
      _ = x.1 j := by rw [hj_eq]
  have h_fixed_coordinate_support_bound :
      ∀ (ρ : Ω) (a : Fin (Fintype.card I)),
        let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
          FinitePushforward ambientLaw
            (fun x : I → A => fun b : Fin (Fintype.card I) =>
              x ((order ρ).symm b));
        let pairLaw : FiniteProbabilityLaw (A × (Fin a.val → A)) :=
          FinitePushforward reindexedLaw
            (fun y =>
              (y a,
                fun b : Fin a.val =>
                  y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩));
        let prefixRep : (Fin a.val → A) → {x // x ∈ X} := fun t =>
          if hm : (FiniteMarginalRight pairLaw).mass t = 0 then
            Classical.choice inferInstance
          else
            Classical.choose
              (h_positive_prefix_has_representative ρ a t (by
                simpa [pairLaw, reindexedLaw] using hm));
        FiniteConditionalEntropy pairLaw ≤
          (Finset.univ : Finset (Fin a.val → A)).sum fun t =>
            (FiniteMarginalRight pairLaw).mass t *
              Real.log ((available ρ (prefixRep t).1 ((order ρ).symm a)).card : ℝ) := by
    intro ρ a
    let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
      FinitePushforward ambientLaw
        (fun x : I → A => fun b : Fin (Fintype.card I) =>
          x ((order ρ).symm b))
    let pairLaw : FiniteProbabilityLaw (A × (Fin a.val → A)) :=
      FinitePushforward reindexedLaw
        (fun y =>
          (y a,
            fun b : Fin a.val =>
              y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))
    let prefixRep : (Fin a.val → A) → {x // x ∈ X} := fun t =>
      if hm : (FiniteMarginalRight pairLaw).mass t = 0 then
        Classical.choice inferInstance
      else
        Classical.choose
          (h_positive_prefix_has_representative ρ a t (by
            simpa [pairLaw, reindexedLaw] using hm))
    dsimp only
    refine ConditionalEntropyRangeBound pairLaw
      (fun t => available ρ (prefixRep t).1 ((order ρ).symm a)) ?_ ?_
    · intro t hm
      refine ⟨(prefixRep t).1 ((order ρ).symm a), ?_⟩
      rw [havailable ρ (prefixRep t).1 ((order ρ).symm a)
        ((prefixRep t).1 ((order ρ).symm a)) (prefixRep t).2]
      exact ⟨(prefixRep t).1, (prefixRep t).2, by intro j _hj; rfl, rfl⟩
    · intro t s hm hcond
      have hprefix :
          ∀ b : Fin a.val,
            (prefixRep t).1
                ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) = t b := by
        dsimp [prefixRep]
        rw [dif_neg hm]
        exact Classical.choose_spec
          (h_positive_prefix_has_representative ρ a t (by
            simpa [pairLaw, reindexedLaw] using hm))
      exact h_conditional_support_available ρ a t s
        (by simpa [pairLaw, reindexedLaw] using hm)
        (by simpa [pairLaw, reindexedLaw] using hcond)
        (prefixRep t) hprefix
  have h_available_eq_on_prefix :
      ∀ (ρ : Ω) (a : Fin (Fintype.card I)) (x y : {x // x ∈ X}),
        (∀ b : Fin a.val,
          x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) =
            y.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)) →
        available ρ x.1 ((order ρ).symm a) =
          available ρ y.1 ((order ρ).symm a) := by
    intro ρ a x y hxy
    apply Finset.ext
    intro s
    rw [havailable ρ x.1 ((order ρ).symm a) s x.2]
    rw [havailable ρ y.1 ((order ρ).symm a) s y.2]
    constructor
    · rintro ⟨z, hzX, hz_prefix, hz_i⟩
      refine ⟨z, hzX, ?_, hz_i⟩
      intro j hj
      have hj' : ((order ρ) j).val < a.val := by
        have horder_i : (order ρ) ((order ρ).symm a) = a :=
          (order ρ).apply_symm_apply a
        simpa [horder_i] using hj
      have hj_eq :
          (order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩ = j := by
        exact (order ρ).symm_apply_apply j
      calc
        z j = x.1 j := hz_prefix j hj
        _ = x.1 ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) := by
            rw [hj_eq]
        _ = y.1 ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) :=
            hxy ⟨((order ρ) j).val, hj'⟩
        _ = y.1 j := by rw [hj_eq]
    · rintro ⟨z, hzX, hz_prefix, hz_i⟩
      refine ⟨z, hzX, ?_, hz_i⟩
      intro j hj
      have hj' : ((order ρ) j).val < a.val := by
        have horder_i : (order ρ) ((order ρ).symm a) = a :=
          (order ρ).apply_symm_apply a
        simpa [horder_i] using hj
      have hj_eq :
          (order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩ = j := by
        exact (order ρ).symm_apply_apply j
      calc
        z j = y.1 j := hz_prefix j hj
        _ = y.1 ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) := by
            rw [hj_eq]
        _ = x.1 ((order ρ).symm
              ⟨((order ρ) j).val, Nat.lt_trans hj' a.isLt⟩) :=
            (hxy ⟨((order ρ) j).val, hj'⟩).symm
        _ = x.1 j := by rw [hj_eq]
  have h_fixed_coordinate_average :
      ∀ (ρ : Ω) (a : Fin (Fintype.card I)),
        FiniteConditionalEntropy
          (FinitePushforward
            (FinitePushforward ambientLaw
              (fun x : I → A => fun b : Fin (Fintype.card I) =>
                x ((order ρ).symm b)))
            (fun y =>
              (y a,
                fun b : Fin a.val =>
                  y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))) ≤
          (Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            uniformX.mass x *
              Real.log ((available ρ x.1 ((order ρ).symm a)).card : ℝ) := by
    intro ρ a
    let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
      FinitePushforward ambientLaw
        (fun x : I → A => fun b : Fin (Fintype.card I) =>
          x ((order ρ).symm b))
    let pairLaw : FiniteProbabilityLaw (A × (Fin a.val → A)) :=
      FinitePushforward reindexedLaw
        (fun y =>
          (y a,
            fun b : Fin a.val =>
              y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩))
    let prefixOf : {x // x ∈ X} → (Fin a.val → A) := fun x b =>
      x.1 ((order ρ).symm ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)
    let prefixRep : (Fin a.val → A) → {x // x ∈ X} := fun t =>
      if hm : (FiniteMarginalRight pairLaw).mass t = 0 then
        Classical.choice inferInstance
      else
        Classical.choose
          (h_positive_prefix_has_representative ρ a t (by
            simpa [pairLaw, reindexedLaw] using hm))
    have hprefix_law_eq :
        FiniteMarginalRight pairLaw = FinitePushforward uniformX prefixOf := by
      calc
        FiniteMarginalRight pairLaw = FinitePushforward pairLaw Prod.snd := rfl
        _ = FinitePushforward reindexedLaw
            (fun y : Fin (Fintype.card I) → A =>
              fun b : Fin a.val =>
                y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩) := by
          rw [FinitePushforwardComp]
        _ = FinitePushforward ambientLaw
            (fun z : I → A =>
              fun b : Fin a.val =>
                z ((order ρ).symm
                  ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)) := by
          rw [FinitePushforwardComp]
        _ = FinitePushforward uniformX prefixOf := by
          rw [FinitePushforwardComp]
    have hprefixRep_prefix :
        ∀ x : {x // x ∈ X}, prefixOf (prefixRep (prefixOf x)) = prefixOf x := by
      intro x
      have hxmass_pos : 0 < uniformX.mass x := by
        dsimp [uniformX, UniformProbabilityLaw]
        exact inv_pos.mpr
          (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩))
      have hpush_ne :
          (FinitePushforward uniformX prefixOf).mass (prefixOf x) ≠ 0 := by
        unfold FinitePushforward
        dsimp
        apply ne_of_gt
        refine Finset.sum_pos ?_ ⟨x, by simp⟩
        intro y _hy
        dsimp [uniformX, UniformProbabilityLaw]
        exact inv_pos.mpr
          (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨y⟩))
      have hmarg_ne : (FiniteMarginalRight pairLaw).mass (prefixOf x) ≠ 0 := by
        simpa [hprefix_law_eq] using hpush_ne
      dsimp [prefixRep]
      rw [dif_neg hmarg_ne]
      funext b
      exact Classical.choose_spec
          (h_positive_prefix_has_representative ρ a (prefixOf x) (by
            simpa [pairLaw, reindexedLaw] using hmarg_ne))
        b
    have hprefix_average :
        ((Finset.univ : Finset (Fin a.val → A)).sum fun t =>
            (FiniteMarginalRight pairLaw).mass t *
              Real.log ((available ρ (prefixRep t).1 ((order ρ).symm a)).card : ℝ)) =
          ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            uniformX.mass x *
              Real.log ((available ρ x.1 ((order ρ).symm a)).card : ℝ)) := by
      rw [hprefix_law_eq]
      unfold FinitePushforward
      simp only
      conv_lhs =>
        arg 2
        intro t
        rw [Finset.sum_mul]
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro x _hx
      rw [Finset.sum_eq_single (prefixOf x)]
      · have havail :
            available ρ (prefixRep (prefixOf x)).1 ((order ρ).symm a) =
              available ρ x.1 ((order ρ).symm a) := by
          exact h_available_eq_on_prefix ρ a (prefixRep (prefixOf x)) x
            (fun b => congrFun (hprefixRep_prefix x) b)
        simp [havail]
      · intro t _ht hne
        have hne' : prefixOf x ≠ t := fun h => hne h.symm
        simp [hne']
      · intro hnot
        exact (hnot (by simp)).elim
    have hbound := h_fixed_coordinate_support_bound ρ a
    simpa [pairLaw, reindexedLaw, prefixRep] using hbound.trans_eq hprefix_average
  have h_fixed_order_bound :
      ∀ ρ : Ω,
        Real.log (X.card : ℝ) ≤
          (Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            uniformX.mass x *
              (Finset.univ : Finset I).sum fun i =>
                Real.log ((available ρ x.1 i).card : ℝ) := by
    intro ρ
    let reindexedLaw : FiniteProbabilityLaw (Fin (Fintype.card I) → A) :=
      FinitePushforward ambientLaw
        (fun x : I → A => fun a : Fin (Fintype.card I) =>
          x ((order ρ).symm a))
    have hchain :
        Real.log (X.card : ℝ) =
          (Finset.univ : Finset (Fin (Fintype.card I))).sum (fun a =>
            FiniteConditionalEntropy
              (FinitePushforward reindexedLaw
                (fun y =>
                  (y a,
                    fun b : Fin a.val =>
                      y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := by
      calc
        Real.log (X.card : ℝ) = FiniteEntropy reindexedLaw := by
          simpa [reindexedLaw] using (h_reindexed_entropy ρ).symm
        _ = (Finset.univ : Finset (Fin (Fintype.card I))).sum (fun a =>
            FiniteConditionalEntropy
              (FinitePushforward reindexedLaw
                (fun y =>
                  (y a,
                    fun b : Fin a.val =>
                      y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := by
          simpa [reindexedLaw] using h_fixed_order_chain ρ
    calc
      Real.log (X.card : ℝ)
          = (Finset.univ : Finset (Fin (Fintype.card I))).sum (fun a =>
              FiniteConditionalEntropy
                (FinitePushforward reindexedLaw
                  (fun y =>
                    (y a,
                      fun b : Fin a.val =>
                        y ⟨b.val, Nat.lt_trans b.isLt a.isLt⟩)))) := hchain
      _ ≤ (Finset.univ : Finset (Fin (Fintype.card I))).sum (fun a =>
            (Finset.univ : Finset {x // x ∈ X}).sum fun x =>
              uniformX.mass x *
                Real.log ((available ρ x.1 ((order ρ).symm a)).card : ℝ)) := by
        refine Finset.sum_le_sum ?_
        intro a _ha
        simpa [reindexedLaw] using h_fixed_coordinate_average ρ a
      _ = (Finset.univ : Finset {x // x ∈ X}).sum fun x =>
            uniformX.mass x *
              (Finset.univ : Finset I).sum fun i =>
                Real.log ((available ρ x.1 i).card : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro x _hx
        rw [← Finset.mul_sum]
        congr 1
        exact Equiv.sum_comp (order ρ).symm
          (fun i : I => Real.log ((available ρ x.1 i).card : ℝ))
  calc
    Real.log (X.card : ℝ)
        = ((Finset.univ : Finset Ω).sum fun ρ => orderLaw.mass ρ) *
            Real.log (X.card : ℝ) := by
      rw [orderLaw.total, one_mul]
    _ = (Finset.univ : Finset Ω).sum fun ρ =>
          orderLaw.mass ρ * Real.log (X.card : ℝ) := by
      rw [Finset.sum_mul]
    _ ≤ (Finset.univ : Finset Ω).sum fun ρ =>
          orderLaw.mass ρ *
            ((Finset.univ : Finset {x // x ∈ X}).sum fun x =>
              uniformX.mass x *
              (Finset.univ : Finset I).sum fun i =>
                Real.log ((available ρ x.1 i).card : ℝ)) := by
      refine Finset.sum_le_sum ?_
      intro ρ _hρ
      exact mul_le_mul_of_nonneg_left (h_fixed_order_bound ρ) (orderLaw.nonneg ρ)

end EntropyMethodsFormalization
