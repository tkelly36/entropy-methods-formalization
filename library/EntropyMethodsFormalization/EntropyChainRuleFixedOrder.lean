import EntropyMethodsFormalization.EntropyDeterministicMap
import EntropyMethodsFormalization.EntropyPairChainRule
import EntropyMethodsFormalization.FiniteConditionalEntropy
import EntropyMethodsFormalization.FiniteConditionalMass
import EntropyMethodsFormalization.FiniteEntropy
import EntropyMethodsFormalization.FiniteEntropySubsingleton
import EntropyMethodsFormalization.FiniteTelescopingSum
import EntropyMethodsFormalization.FiniteMarginalRight
import EntropyMethodsFormalization.FiniteProbabilityLaw
import EntropyMethodsFormalization.FinitePushforward
import EntropyMethodsFormalization.FinitePushforwardComp

namespace EntropyMethodsFormalization

-- [TABLET NODE: EntropyChainRuleFixedOrder]
theorem EntropyChainRuleFixedOrder {m : ℕ} {Ω : Fin m → Type*}
    [∀ i, Fintype (Ω i)] [Fintype ((i : Fin m) → Ω i)]
    (p : FiniteProbabilityLaw ((i : Fin m) → Ω i)) :
    FiniteEntropy p =
      (Finset.univ : Finset (Fin m)).sum (fun i =>
        FiniteConditionalEntropy
          (FinitePushforward p
            (fun x =>
              (x i,
                fun j : Fin i.val =>
                  x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)))) := by
-- BODY
  classical
  cases m with
  | zero =>
      exact FiniteEntropySubsingleton p
  | succ m =>
      have telescoping_template :
          ∀ (A B : ℕ → ℝ),
            A 0 = 0 →
            (∀ k < Nat.succ m, A (k + 1) = A k + B k) →
            A (Nat.succ m) = (Finset.range (Nat.succ m)).sum B := by
        intro A B h0 hstep
        exact FiniteTelescopingSum (n := Nat.succ m) A B h0 hstep
      let prefixMap (k : ℕ) (hk : k ≤ Nat.succ m) :
          ((i : Fin (Nat.succ m)) → Ω i) →
            ((j : Fin k) → Ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩) :=
        fun x j => x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
      let A : ℕ → ℝ := fun k =>
        if hk : k ≤ Nat.succ m then
          FiniteEntropy (FinitePushforward p (prefixMap k hk))
        else
          0
      let B : ℕ → ℝ := fun k =>
        if hk : k < Nat.succ m then
          FiniteConditionalEntropy
            (FinitePushforward p
              (fun x =>
                (x ⟨k, hk⟩,
                  fun j : Fin k =>
                    x ⟨j.val, Nat.lt_trans j.isLt hk⟩)))
        else
          0
      have hA0 : A 0 = 0 := by
        dsimp [A]
        exact FiniteEntropySubsingleton (FinitePushforward p
          (prefixMap 0 (Nat.zero_le (Nat.succ m))))
      have hstep : ∀ k < Nat.succ m, A (k + 1) = A k + B k := by
        intro k hk
        have hk_le : k ≤ Nat.succ m := Nat.le_of_lt hk
        have hk_succ_le : k + 1 ≤ Nat.succ m := Nat.succ_le_of_lt hk
        let pairLaw : FiniteProbabilityLaw
            (Ω ⟨k, hk⟩ ×
              ((j : Fin k) → Ω ⟨j.val, Nat.lt_trans j.isLt hk⟩)) :=
          FinitePushforward p
            (fun x =>
              (x ⟨k, hk⟩,
                fun j : Fin k =>
                  x ⟨j.val, Nat.lt_trans j.isLt hk⟩))
        have hchain :
            FiniteEntropy pairLaw =
              FiniteEntropy (FiniteMarginalRight pairLaw) +
                FiniteConditionalEntropy pairLaw := by
          exact EntropyPairChainRule pairLaw
        have hright :
            FiniteEntropy (FiniteMarginalRight pairLaw) =
              FiniteEntropy (FinitePushforward p (prefixMap k hk_le)) := by
          have hright_law :
              FiniteMarginalRight pairLaw =
                FinitePushforward p (prefixMap k hk_le) := by
            dsimp [pairLaw, FiniteMarginalRight]
            simpa [prefixMap] using
              (FinitePushforwardComp p
                (fun x =>
                  (x ⟨k, hk⟩,
                    fun j : Fin k =>
                      x ⟨j.val, Nat.lt_trans j.isLt hk⟩))
                Prod.snd)
          rw [hright_law]
        have hpair_prefix :
            FiniteEntropy pairLaw =
              FiniteEntropy (FinitePushforward p (prefixMap (k + 1) hk_succ_le)) := by
          let prefixToPair :
              (((j : Fin (k + 1)) →
                  Ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_succ_le⟩) →
                Ω ⟨k, hk⟩ ×
                  ((j : Fin k) → Ω ⟨j.val, Nat.lt_trans j.isLt hk⟩)) :=
            fun y =>
              (by
                simpa using y ⟨k, Nat.lt_succ_self k⟩,
                fun j => by
                  simpa using y
                    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self k)⟩)
          let pairToPrefix :
              (Ω ⟨k, hk⟩ ×
                  ((j : Fin k) → Ω ⟨j.val, Nat.lt_trans j.isLt hk⟩)) →
                ((j : Fin (k + 1)) →
                  Ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_succ_le⟩) :=
            fun z j => by
              by_cases hj : j.val = k
              · have hfin : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
                rw [hfin]
                simpa using z.1
              · have hjlt : j.val < k := by omega
                simpa using z.2 ⟨j.val, hjlt⟩
          let prefixLaw :
              FiniteProbabilityLaw
                (((j : Fin (k + 1)) →
                  Ω ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk_succ_le⟩)) :=
            FinitePushforward p (prefixMap (k + 1) hk_succ_le)
          have hprefixToPair_comp :
              FinitePushforward prefixLaw prefixToPair = pairLaw := by
            have hcomp :
                FinitePushforward prefixLaw prefixToPair =
                  FinitePushforward p
                    (fun x => prefixToPair (prefixMap (k + 1) hk_succ_le x)) := by
              dsimp [prefixLaw]
              exact FinitePushforwardComp p (prefixMap (k + 1) hk_succ_le)
                prefixToPair
            have hfun :
                (fun x => prefixToPair (prefixMap (k + 1) hk_succ_le x)) =
                  (fun x =>
                    (x ⟨k, hk⟩,
                      fun j : Fin k =>
                        x ⟨j.val, Nat.lt_trans j.isLt hk⟩)) := by
              funext x
              ext j
              · simp [prefixToPair, prefixMap]
              · simp [prefixToPair, prefixMap]
            rw [hcomp, hfun]
          have hprefix_roundtrip :
              ∀ y, pairToPrefix (prefixToPair y) = y := by
            intro y
            funext j
            by_cases hj : j.val = k
            · have hfin : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hj
              rw [hfin]
              simp [pairToPrefix, prefixToPair]
            · have hjlt : j.val < k := by omega
              simp [pairToPrefix, prefixToPair, hj]
          have hentropy_prefix_pair :
              FiniteEntropy prefixLaw =
                FiniteEntropy (FinitePushforward prefixLaw prefixToPair) := by
            exact (EntropyDeterministicMap prefixLaw prefixToPair).2 pairToPrefix
              (by
                intro y hy
                exact hprefix_roundtrip y)
          rw [hprefixToPair_comp] at hentropy_prefix_pair
          exact hentropy_prefix_pair.symm
        dsimp [A, B]
        rw [dif_pos hk_succ_le, dif_pos hk_le, dif_pos hk]
        change
          FiniteEntropy (FinitePushforward p (prefixMap (k + 1) hk_succ_le)) =
            FiniteEntropy (FinitePushforward p (prefixMap k hk_le)) +
              FiniteConditionalEntropy pairLaw
        rw [← hright, ← hchain]
        exact hpair_prefix.symm
      have htelescoped :
          A (Nat.succ m) = (Finset.range (Nat.succ m)).sum B :=
        telescoping_template A B hA0 hstep
      have hfull_prefix : A (Nat.succ m) = FiniteEntropy p := by
        dsimp [A]
        rw [dif_pos le_rfl]
        symm
        exact (@EntropyDeterministicMap
          ((i : Fin (Nat.succ m)) → Ω i)
          ((j : Fin (Nat.succ m)) → Ω j)
          _
          (@Pi.instFintype (Fin (Nat.succ m)) Ω _ _ inferInstance)
          p (prefixMap (Nat.succ m) le_rfl)).2
          (fun y i => y i)
          (by
            intro x hx
            funext i
            simp [prefixMap])
      have hsum_reindex :
          (Finset.range (Nat.succ m)).sum B =
            (Finset.univ : Finset (Fin (Nat.succ m))).sum (fun i =>
              FiniteConditionalEntropy
                (FinitePushforward p
                  (fun x =>
                    (x i,
                      fun j : Fin i.val =>
                        x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)))) := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => B k) (Nat.succ m)]
        refine Finset.sum_congr rfl ?_
        intro i hi
        dsimp [B]
        rw [dif_pos i.isLt]
      calc
        FiniteEntropy p = A (Nat.succ m) := hfull_prefix.symm
        _ = (Finset.range (Nat.succ m)).sum B := htelescoped
        _ =
            (Finset.univ : Finset (Fin (Nat.succ m))).sum (fun i =>
              FiniteConditionalEntropy
                (FinitePushforward p
                  (fun x =>
                    (x i,
                      fun j : Fin i.val =>
                        x ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)))) := hsum_reindex

end EntropyMethodsFormalization
