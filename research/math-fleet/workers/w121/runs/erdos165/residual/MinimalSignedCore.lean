import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos165.MinimalSignedCore

variable {V Q : Type*} [DecidableEq V] [DecidableEq Q]

/-- The blocker operator is monotone under inclusion. -/
def BlockerMonotone (B : Finset V → Finset Q) : Prop :=
  ∀ ⦃T U : Finset V⦄, T ⊆ U → B T ⊆ B U

/-- An inclusion-minimal failure of the signed Hall cardinal inequality. -/
def MinimalFailure (B : Finset V → Finset Q) (U : Finset V) : Prop :=
  (B U).card < U.card ∧
    ∀ T ⊆ U, T ≠ U → T.card ≤ (B T).card

theorem exists_minimal_failure (B : Finset V → Finset Q)
    (W : Finset V) (hW : (B W).card < W.card) :
    ∃ U ⊆ W, MinimalFailure B U := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ T ⊆ W, T.card = n ∧ (B T).card < T.card
  have hex : ∃ n, P n := ⟨W.card, W, fun _ h => h, rfl, hW⟩
  obtain ⟨U, hUW, hUn, hUbad⟩ := Nat.find_spec hex
  refine ⟨U, hUW, hUbad, ?_⟩
  intro T hTU hne
  by_contra hn
  have hlt : T.card < U.card := by
    by_contra hnlt
    exact hne (Finset.eq_of_subset_of_card_le hTU (by omega))
  have hP : P T.card := ⟨T, hTU.trans hUW, rfl, by omega⟩
  have hmin := Nat.find_min' hex hP
  omega

theorem erase_persistence (B : Finset V → Finset Q)
    (hmono : BlockerMonotone B) (U : Finset V)
    (hmin : MinimalFailure B U) {u : V} (hu : u ∈ U) :
    (B U).card + 1 = U.card ∧ B (U.erase u) = B U := by
  classical
  have hsub : U.erase u ⊆ U := Finset.erase_subset _ _
  have hne : U.erase u ≠ U := by
    intro he
    have hm : u ∈ U.erase u := he.symm ▸ hu
    exact (Finset.mem_erase.mp hm).1 rfl
  have hle := hmin.2 _ hsub hne
  have hcard := Finset.card_erase_of_mem hu
  have hbsub := hmono hsub
  have hbc := Finset.card_le_card hbsub
  have hbad := hmin.1
  exact ⟨by omega, Finset.eq_of_subset_of_card_le hbsub (by omega)⟩

theorem exact_deficit (B : Finset V → Finset Q)
    (hmono : BlockerMonotone B) (U : Finset V)
    (hmin : MinimalFailure B U) : (B U).card + 1 = U.card := by
  have hpos : 0 < U.card := by
    have := hmin.1
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
  exact (erase_persistence B hmono U hmin hu).1

/-- If deleting a nonempty support T disables all blockers of J, the
minimal deficient set has strictly more support vertices than blockers. -/
theorem support_expansion (B : Finset V → Finset Q)
    (hmono : BlockerMonotone B) (U T : Finset V) (J : Finset Q)
    (hmin : MinimalFailure B U) (hTU : T ⊆ U) (hT : T.Nonempty)
    (hJ : J ⊆ B U) (hdis : Disjoint J (B (U \ T))) :
    J.card + 1 ≤ T.card := by
  classical
  have hsub : U \ T ⊆ U := fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨t, ht⟩ := hT
  have hne : U \ T ≠ U := by
    intro h
    have hm : t ∈ U \ T := h.symm ▸ hTU ht
    exact (Finset.mem_sdiff.mp hm).2 ht
  have hle := hmin.2 _ hsub hne
  have hdiff : (U \ T).card + T.card = U.card := by
    have hp : (U \ T) ∪ T = U := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hTU h
      · intro hx
        by_cases ht' : x ∈ T
        · exact Or.inr ht'
        · exact Or.inl ⟨hx, ht'⟩
    have hd : Disjoint (U \ T) T := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx ht'
      exact (Finset.mem_sdiff.mp hx).2 ht'
    have hc := congrArg Finset.card hp
    rw [Finset.card_union_of_disjoint hd] at hc
    exact hc
  have hbsub : J ∪ B (U \ T) ⊆ B U := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hJ hx
    · exact hmono hsub hx
  have hb := Finset.card_le_card hbsub
  rw [Finset.card_union_of_disjoint hdis] at hb
  have hex := exact_deficit B hmono U hmin
  omega

end Erdos165.MinimalSignedCore

#print axioms Erdos165.MinimalSignedCore.exists_minimal_failure
#print axioms Erdos165.MinimalSignedCore.erase_persistence
#print axioms Erdos165.MinimalSignedCore.exact_deficit
#print axioms Erdos165.MinimalSignedCore.support_expansion
