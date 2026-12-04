import W34Pruning
import W34PairIncidence
import W34IncidenceBasic

/-!
# Exact coordinate capacities of mixed signed atoms

The counts here apply to the explicit two-tag atom representation. A label of a
proper three-by-three block lies in exactly nine atoms. In the ambient universe,
the positive and negative coordinate capacities have the same doubled count.
-/

open scoped BigOperators

namespace W34CoordinateIncidence

open W34MixedTriples W34Pruning W34PairIncidence W34IncidenceBasic

theorem card_sigma_filter_fst
    (Q : Finset ℕ) (S : ℕ → Finset (ℕ × ℕ)) (x : ℕ) :
    ((Q.sigma S).filter (fun t => x = t.1)).card =
      if x ∈ Q then (S x).card else 0 := by
  rw [Finset.filter_sigma, Finset.card_sigma]
  simp only [Finset.filter_const]
  calc
    _ = ∑ y ∈ Q, if x = y then (S y).card else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : x = y <;> simp [h]
    _ = _ := by simp

theorem card_blockDomain_pair (P Q : Finset ℕ) (x : ℕ) :
    ((blockDomain P Q).filter (fun t => x = t.2.1 ∨ x = t.2.2)).card =
      Q.card * (incidentPairs P x).card := by
  have hEq :
      (blockDomain P Q).filter (fun t => x = t.2.1 ∨ x = t.2.2) =
        Q.sigma (fun _ => incidentPairs P x) := by
    ext t
    simp [blockDomain, incidentPairs, Finset.mem_sigma, eq_comm, and_assoc]
  rw [hEq, Finset.card_sigma]
  exact Finset.sum_const_nat (fun _ _ => rfl)

theorem card_blockDomain_singleton (P Q : Finset ℕ) (x : ℕ) :
    ((blockDomain P Q).filter (fun t => x = t.1)).card =
      if x ∈ Q then P.card.choose 2 else 0 := by
  simpa only [blockDomain, card_strictPairs] using
    card_sigma_filter_fst Q (fun _ => strictPairs P) x

theorem card_blockAtoms_positive (P Q : Finset ℕ) (x : ℕ) :
    ((blockAtoms P Q).filter (fun a => x ∈ positiveLabels a)).card =
      if x ∈ P then Q.card * (P.card - 1) + Q.card.choose 2 else 0 := by
  rw [blockAtoms, card_filter_disjSum]
  simp only [positiveLabels, Finset.mem_insert, Finset.mem_singleton]
  rw [card_blockDomain_pair, card_blockDomain_singleton]
  by_cases hx : x ∈ P
  · rw [card_incidentPairs_of_mem hx]
    simp [hx]
  · rw [card_incidentPairs_of_not_mem hx]
    simp [hx]

theorem card_blockAtoms_negative (P Q : Finset ℕ) (x : ℕ) :
    ((blockAtoms P Q).filter (fun a => x ∈ negativeLabels a)).card =
      if x ∈ Q then P.card * (Q.card - 1) + P.card.choose 2 else 0 := by
  rw [blockAtoms, card_filter_disjSum]
  simp only [negativeLabels, Finset.mem_insert, Finset.mem_singleton]
  rw [card_blockDomain_singleton, card_blockDomain_pair]
  by_cases hx : x ∈ Q
  · rw [card_incidentPairs_of_mem hx]
    simp [hx, Nat.add_comm]
  · rw [card_incidentPairs_of_not_mem hx]
    simp [hx]

theorem signedLabels_subset_block {P Q : Finset ℕ} {a : Atom}
    (ha : a ∈ blockAtoms P Q) :
    positiveLabels a ⊆ P ∧ negativeLabels a ⊆ Q := by
  cases a with
  | inl t =>
    have ht : t ∈ blockDomain P Q := by
      simpa only [blockAtoms, Finset.inl_mem_disjSum] using ha
    rcases mem_blockDomain.mp ht with ⟨hx, hy, hc, _⟩
    constructor
    · intro i hi
      simp only [positiveLabels, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hx
      · exact hy
    · intro i hi
      have heq : i = t.1 := by
        simpa only [negativeLabels, Finset.mem_singleton] using hi
      exact heq.symm ▸ hc
  | inr t =>
    have ht : t ∈ blockDomain Q P := by
      simpa only [blockAtoms, Finset.inr_mem_disjSum] using ha
    rcases mem_blockDomain.mp ht with ⟨hx, hy, hc, _⟩
    constructor
    · intro i hi
      have heq : i = t.1 := by
        simpa only [positiveLabels, Finset.mem_singleton] using hi
      exact heq.symm ▸ hc
    · intro i hi
      simp only [negativeLabels, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hx
      · exact hy

theorem card_coordinate_eq_add
    (S : Finset Atom) (x : ℕ)
    (hdis : ∀ a ∈ S, Disjoint (positiveLabels a) (negativeLabels a)) :
    (S.filter (fun a => x ∈ atomLabels a)).card =
      (S.filter (fun a => x ∈ positiveLabels a)).card +
        (S.filter (fun a => x ∈ negativeLabels a)).card := by
  have hEq : S.filter (fun a => x ∈ atomLabels a) =
      (S.filter (fun a => x ∈ positiveLabels a)) ∪
        (S.filter (fun a => x ∈ negativeLabels a)) := by
    ext a
    simp only [Finset.mem_filter, atomLabels_eq_union, Finset.mem_union]
    tauto
  have hDisjoint : Disjoint
      (S.filter (fun a => x ∈ positiveLabels a))
      (S.filter (fun a => x ∈ negativeLabels a)) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp (hdis a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  rw [hEq, Finset.card_union_of_disjoint hDisjoint]

theorem card_blockAtoms_coordinate {P Q : Finset ℕ} (x : ℕ)
    (hPQ : Disjoint P Q) (hcP : P.card = 3) (hcQ : Q.card = 3) :
    ((blockAtoms P Q).filter (fun a => x ∈ atomLabels a)).card =
      if x ∈ P ∪ Q then 9 else 0 := by
  have hdis : ∀ a ∈ blockAtoms P Q,
      Disjoint (positiveLabels a) (negativeLabels a) := by
    intro a ha
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp hPQ
      ((signedLabels_subset_block ha).1 hi)
      ((signedLabels_subset_block ha).2 hj)
  rw [card_coordinate_eq_add _ _ hdis,
    card_blockAtoms_positive, card_blockAtoms_negative, hcP, hcQ]
  by_cases hxP : x ∈ P <;> by_cases hxQ : x ∈ Q
  · exact (Finset.disjoint_left.mp hPQ hxP hxQ).elim
  · simp [hxP, hxQ]
  · simp [hxP, hxQ]
  · simp [hxP, hxQ]

theorem card_blockAtoms_coordinate_le {P Q : Finset ℕ} (x : ℕ)
    (hPQ : Disjoint P Q) (hcP : P.card = 3) (hcQ : Q.card = 3) :
    ((blockAtoms P Q).filter (fun a => x ∈ atomLabels a)).card ≤ 9 := by
  rw [card_blockAtoms_coordinate x hPQ hcP hcQ]
  split_ifs <;> omega

theorem card_properDomain_singleton {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    ((properDomain A).filter (fun t => x = t.1)).card =
      (A.card - 1).choose 2 := by
  rw [properDomain, card_sigma_filter_fst]
  simp [hx, card_strictPairs, Finset.card_erase_of_mem hx]

theorem card_properDomain_pair {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    ((properDomain A).filter (fun t => x = t.2.1 ∨ x = t.2.2)).card =
      (A.card - 1) * (A.card - 2) := by
  have hEq :
      (properDomain A).filter (fun t => x = t.2.1 ∨ x = t.2.2) =
        A.sigma (fun c => incidentPairs (A.erase c) x) := by
    ext t
    simp [properDomain, incidentPairs, Finset.mem_sigma, eq_comm, and_assoc]
  rw [hEq, Finset.card_sigma]
  have hxZero : (incidentPairs (A.erase x) x).card = 0 :=
    card_incidentPairs_of_not_mem (by simp)
  calc
    _ = (∑ c ∈ A.erase x, (incidentPairs (A.erase c) x).card) +
        (incidentPairs (A.erase x) x).card :=
      (Finset.sum_erase_add A (fun c => (incidentPairs (A.erase c) x).card) hx).symm
    _ = (A.erase x).card * (A.card - 2) := by
      rw [hxZero, Nat.add_zero]
      apply Finset.sum_const_nat
      intro c hc
      rcases Finset.mem_erase.mp hc with ⟨hcx, hcA⟩
      have hxc : x ∈ A.erase c := Finset.mem_erase.mpr ⟨Ne.symm hcx, hx⟩
      rw [card_incidentPairs_of_mem hxc, Finset.card_erase_of_mem hcA]
      omega
    _ = _ := by rw [Finset.card_erase_of_mem hx]

theorem twice_card_universeAtoms_positive {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    2 * ((universeAtoms A).filter (fun a => x ∈ positiveLabels a)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  rw [universeAtoms, card_filter_disjSum]
  simp only [positiveLabels, Finset.mem_insert, Finset.mem_singleton]
  rw [card_properDomain_pair hx, card_properDomain_singleton hx]
  have hchoose := W34Signed.twice_choose_two (A.card - 1)
  have hsub : A.card - 1 - 1 = A.card - 2 := by omega
  rw [hsub] at hchoose
  nlinarith

theorem twice_card_universeAtoms_negative {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    2 * ((universeAtoms A).filter (fun a => x ∈ negativeLabels a)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  rw [universeAtoms, card_filter_disjSum]
  simp only [negativeLabels, Finset.mem_insert, Finset.mem_singleton]
  rw [card_properDomain_singleton hx, card_properDomain_pair hx]
  have hchoose := W34Signed.twice_choose_two (A.card - 1)
  have hsub : A.card - 1 - 1 = A.card - 2 := by omega
  rw [hsub] at hchoose
  nlinarith

theorem signedLabels_disjoint_in_universe {A : Finset ℕ} {a : Atom}
    (ha : a ∈ universeAtoms A) :
    Disjoint (positiveLabels a) (negativeLabels a) := by
  cases a with
  | inl t =>
    have ht : t ∈ properDomain A := by
      simpa only [universeAtoms, Finset.inl_mem_disjSum] using ha
    rcases mem_properDomain.mp ht with ⟨_, _, _, _, hca, hcb⟩
    apply Finset.disjoint_left.mpr
    intro i hi hj
    simp only [positiveLabels, Finset.mem_insert, Finset.mem_singleton] at hi
    have hic : i = t.1 := by
      simpa only [negativeLabels, Finset.mem_singleton] using hj
    rcases hi with hia | hib
    · exact hca (hic.symm.trans hia)
    · exact hcb (hic.symm.trans hib)
  | inr t =>
    have ht : t ∈ properDomain A := by
      simpa only [universeAtoms, Finset.inr_mem_disjSum] using ha
    rcases mem_properDomain.mp ht with ⟨_, _, _, _, hca, hcb⟩
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hic : i = t.1 := by
      simpa only [positiveLabels, Finset.mem_singleton] using hi
    simp only [negativeLabels, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with hia | hib
    · exact hca (hic.symm.trans hia)
    · exact hcb (hic.symm.trans hib)

theorem card_universeAtoms_coordinate {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    ((universeAtoms A).filter (fun a => x ∈ atomLabels a)).card =
      3 * (A.card - 1) * (A.card - 2) := by
  rw [card_coordinate_eq_add (universeAtoms A) x
    (fun _ ha => signedLabels_disjoint_in_universe ha)]
  have hp := twice_card_universeAtoms_positive hx
  have hn := twice_card_universeAtoms_negative hx
  omega

end W34CoordinateIncidence
