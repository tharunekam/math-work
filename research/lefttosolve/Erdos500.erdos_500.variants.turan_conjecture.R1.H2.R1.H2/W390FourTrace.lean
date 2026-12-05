import W390PartitionLink

/-! Four-column neighborhood obstruction from matching, split, and partition avoidance. -/

namespace W390FourTrace

open W390LinkVC
open W390PartitionLink

variable {V : Type*}

private theorem adjacent_of_incomparable {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) {x y a b : V}
    (hxa : A x a = true) (hyb : A y b = true) (hxb : A x b = false)
    (hya : A y a = false) (hab : A a b = false) : A x y = true := by
  cases hxy : A x y with
  | true => rfl
  | false =>
    exact (hm x a y b ⟨hxa, hyb, hxy, hxb, (symm a y).trans hya, hab⟩).elim

private theorem separated_of_edge {A : V → V → Bool} (hm : AvoidsMatching A)
    {x y a b : V} (hab : A a b = true)
    (hxa : A x a = false) (hxb : A x b = false)
    (hya : A y a = false) (hyb : A y b = false) : A x y = false := by
  cases hxy : A x y with
  | false => rfl
  | true => exact (hm x y a b ⟨hxy, hab, hxa, hxb, hya, hyb⟩).elim

private theorem complementary_indices :
    ∀ i j : Fin 4, i ≠ j →
      ∃ k l : Fin 4, i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
  decide

private theorem fourth_index :
    ∀ i j t : Fin 4, i ≠ j → t ≠ i → t ≠ j →
      ∃ u : Fin 4, u ≠ i ∧ u ≠ j ∧ u ≠ t := by
  decide

/-- Singleton traces and pair traces force four columns to form a clique. -/
private theorem columns_clique {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    (s single : Fin 4 → V) (pair : Fin 4 → Fin 4 → V)
    (hsingle : ∀ i k, A (single i) (s k) = decide (k = i))
    (hpair : ∀ i j k, A (pair i j) (s k) = decide (k = i ∨ k = j)) :
    ∀ i j : Fin 4, i ≠ j → A (s i) (s j) = true := by
  intro i j hij
  cases off : A (s i) (s j) with
  | true => rfl
  | false =>
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := complementary_indices i j hij
    have row_edge : A (single i) (single j) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hsingle i i) (by simpa using hsingle j j)
        (by simpa [Ne.symm hij] using hsingle i j)
        (by simpa [hij] using hsingle j i) off
    have off_complement : A (s k) (s l) = false := by
      cases on : A (s k) (s l) with
      | false => rfl
      | true =>
        exact (hm (single i) (single j) (s k) (s l) ⟨row_edge, on,
          by simpa [Ne.symm hik] using hsingle i k,
          by simpa [Ne.symm hil] using hsingle i l,
          by simpa [Ne.symm hjk] using hsingle j k,
          by simpa [Ne.symm hjl] using hsingle j l⟩).elim
    have e01 : A (pair i k) (pair i l) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair i k k) (by simpa using hpair i l l)
        (by simpa [Ne.symm hil, Ne.symm hkl] using hpair i k l)
        (by simpa [Ne.symm hik, hkl] using hpair i l k) off_complement
    have e02 : A (pair i k) (pair j k) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair i k i) (by simpa using hpair j k j)
        (by simpa [Ne.symm hij, hjk] using hpair i k j)
        (by simpa [hij, hik] using hpair j k i) off
    have e03 : A (pair i k) (pair j l) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair i k i) (by simpa using hpair j l j)
        (by simpa [Ne.symm hij, hjk] using hpair i k j)
        (by simpa [hij, hil] using hpair j l i) off
    have e12 : A (pair i l) (pair j k) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair i l i) (by simpa using hpair j k j)
        (by simpa [Ne.symm hij, hjl] using hpair i l j)
        (by simpa [hij, hik] using hpair j k i) off
    have e13 : A (pair i l) (pair j l) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair i l i) (by simpa using hpair j l j)
        (by simpa [Ne.symm hij, hjl] using hpair i l j)
        (by simpa [hij, hil] using hpair j l i) off
    have e23 : A (pair j k) (pair j l) = true :=
      adjacent_of_incomparable symm hm
        (by simpa using hpair j k k) (by simpa using hpair j l l)
        (by simpa [Ne.symm hjl, Ne.symm hkl] using hpair j k l)
        (by simpa [Ne.symm hjk, hkl] using hpair j l k) off_complement
    exact (hs (pair i k) (pair i l) (pair j k) (pair j l) (s i) (s j)
      ⟨e01, e02, e03, e12, e13, e23, off,
        (symm _ _).trans (by simpa using hpair i k i),
        (symm _ _).trans (by simpa using hpair i l i),
        (symm _ _).trans (by simpa [hij, hik] using hpair j k i),
        (symm _ _).trans (by simpa [hij, hil] using hpair j l i),
        (symm _ _).trans (by simpa [Ne.symm hij, hjk] using hpair i k j),
        (symm _ _).trans (by simpa [Ne.symm hij, hjl] using hpair i l j),
        (symm _ _).trans (by simpa using hpair j k j),
        (symm _ _).trans (by simpa using hpair j l j)⟩).elim

/-- Singleton and pair traces on four columns contradict the three exclusions. -/
theorem four_traces_forbidden {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    (hp : AvoidsPartition A) (s : Fin 4 → V)
    (singles : ∀ i : Fin 4, ∃ x, ∀ k : Fin 4, A x (s k) = decide (k = i))
    (pairs : ∀ i j : Fin 4, ∃ x, ∀ k : Fin 4,
      A x (s k) = decide (k = i ∨ k = j)) : False := by
  classical
  choose single hsingle using singles
  choose pair hpair using pairs
  have clique := columns_clique symm hm hs s single pair hsingle hpair
  have independent (i j : Fin 4) (hij : i ≠ j) : A (single i) (single j) = false := by
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := complementary_indices i j hij
    exact separated_of_edge hm (clique k l hkl)
      (by simpa [Ne.symm hik] using hsingle i k)
      (by simpa [Ne.symm hil] using hsingle i l)
      (by simpa [Ne.symm hjk] using hsingle j k)
      (by simpa [Ne.symm hjl] using hsingle j l)
  have inside (i j t : Fin 4) (hij : i ≠ j) (ht : t = i ∨ t = j) :
      A (single t) (pair i j) = false := by
    obtain ⟨k, l, hik, hil, hjk, hjl, hkl⟩ := complementary_indices i j hij
    have htk : t ≠ k := by rcases ht with rfl | rfl <;> assumption
    have htl : t ≠ l := by rcases ht with rfl | rfl <;> assumption
    exact separated_of_edge hm (clique k l hkl)
      (by simpa [Ne.symm htk] using hsingle t k)
      (by simpa [Ne.symm htl] using hsingle t l)
      (by simpa [Ne.symm hik, Ne.symm hjk] using hpair i j k)
      (by simpa [Ne.symm hil, Ne.symm hjl] using hpair i j l)
  have outside (i j t : Fin 4) (hij : i ≠ j) (hti : t ≠ i) (htj : t ≠ j) :
      A (single t) (pair i j) = true := by
    obtain ⟨u, hui, huj, hut⟩ := fourth_index i j t hij hti htj
    cases htp : A (single t) (pair i j) with
    | true => rfl
    | false =>
      cases hup : A (single u) (pair i j) with
      | true =>
        exact (hm (single u) (pair i j) (single t) (s t)
          ⟨hup, by simpa using hsingle t t, independent u t hut,
            by simpa [Ne.symm hut] using hsingle u t,
            (symm _ _).trans htp,
            by simpa [hti, htj] using hpair i j t⟩).elim
      | false =>
        exact (hp (s t) (s u) (s i) (s j) (single t) (single u) (pair i j)
          ⟨clique t u (Ne.symm hut), clique t i hti, clique t j htj,
            clique u i hui, clique u j huj, clique i j hij,
            independent t u (Ne.symm hut), htp, hup,
            by simpa using hsingle t t,
            by simpa [hut] using hsingle t u,
            by simpa [Ne.symm hti] using hsingle t i,
            by simpa [Ne.symm htj] using hsingle t j,
            by simpa [Ne.symm hut] using hsingle u t,
            by simpa using hsingle u u,
            by simpa [Ne.symm hui] using hsingle u i,
            by simpa [Ne.symm huj] using hsingle u j,
            by simpa [hti, htj] using hpair i j t,
            by simpa [hui, huj] using hpair i j u,
            by simpa using hpair i j i,
            by simpa using hpair i j j⟩).elim
  have incidence (i j : Fin 4) (hij : i ≠ j) (t : Fin 4) :
      A (pair i j) (single t) = decide (t ≠ i ∧ t ≠ j) := by
    rw [symm (pair i j) (single t)]
    by_cases hti : t = i
    · subst t
      simpa using inside i j i hij (Or.inl rfl)
    · by_cases htj : t = j
      · subst t
        simpa using inside i j j hij (Or.inr rfl)
      · simpa [hti, htj] using outside i j t hij hti htj
  have e01 : A (pair 0 2) (pair 0 3) = true :=
    adjacent_of_incomparable symm hm
      (incidence 0 2 (by decide) 3) (incidence 0 3 (by decide) 2)
      (incidence 0 2 (by decide) 2) (incidence 0 3 (by decide) 3)
      (independent 3 2 (by decide))
  have e02 : A (pair 0 2) (pair 1 2) = true :=
    adjacent_of_incomparable symm hm
      (incidence 0 2 (by decide) 1) (incidence 1 2 (by decide) 0)
      (incidence 0 2 (by decide) 0) (incidence 1 2 (by decide) 1)
      (independent 1 0 (by decide))
  have e03 : A (pair 0 2) (pair 1 3) = true :=
    adjacent_of_incomparable symm hm
      (incidence 0 2 (by decide) 1) (incidence 1 3 (by decide) 0)
      (incidence 0 2 (by decide) 0) (incidence 1 3 (by decide) 1)
      (independent 1 0 (by decide))
  have e12 : A (pair 0 3) (pair 1 2) = true :=
    adjacent_of_incomparable symm hm
      (incidence 0 3 (by decide) 1) (incidence 1 2 (by decide) 0)
      (incidence 0 3 (by decide) 0) (incidence 1 2 (by decide) 1)
      (independent 1 0 (by decide))
  have e13 : A (pair 0 3) (pair 1 3) = true :=
    adjacent_of_incomparable symm hm
      (incidence 0 3 (by decide) 1) (incidence 1 3 (by decide) 0)
      (incidence 0 3 (by decide) 0) (incidence 1 3 (by decide) 1)
      (independent 1 0 (by decide))
  have e23 : A (pair 1 2) (pair 1 3) = true :=
    adjacent_of_incomparable symm hm
      (incidence 1 2 (by decide) 3) (incidence 1 3 (by decide) 2)
      (incidence 1 2 (by decide) 2) (incidence 1 3 (by decide) 3)
      (independent 3 2 (by decide))
  exact hs (pair 0 2) (pair 0 3) (pair 1 2) (pair 1 3) (single 1) (single 0)
    ⟨e01, e02, e03, e12, e13, e23, independent 1 0 (by decide),
      (symm _ _).trans (incidence 0 2 (by decide) 1),
      (symm _ _).trans (incidence 0 3 (by decide) 1),
      (symm _ _).trans (incidence 1 2 (by decide) 1),
      (symm _ _).trans (incidence 1 3 (by decide) 1),
      (symm _ _).trans (incidence 0 2 (by decide) 0),
      (symm _ _).trans (incidence 0 3 (by decide) 0),
      (symm _ _).trans (incidence 1 2 (by decide) 0),
      (symm _ _).trans (incidence 1 3 (by decide) 0)⟩

/-- Neighborhood VC dimension is at most three under the three graph exclusions. -/
theorem four_columns_forbidden [DecidableEq V] {A : V → V → Bool}
    (symm : ∀ x y, A x y = A y x) (hm : AvoidsMatching A) (hs : AvoidsSplit A)
    (hp : AvoidsPartition A) {S : Finset V} (hcard : 4 ≤ S.card) :
    ¬ (∀ T : Finset V, T ⊆ S → ∃ x : V, ∀ v ∈ S, A x v = decide (v ∈ T)) := by
  classical
  intro shattered
  obtain ⟨T, sub, count⟩ := Finset.exists_subset_card_eq hcard
  let e : T ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using count)
  let s (i : Fin 4) : V := (e.symm i).val
  have inj : Function.Injective s := Subtype.val_injective.comp e.symm.injective
  have mem (i : Fin 4) : s i ∈ S := sub (e.symm i).property
  have singles (i : Fin 4) : ∃ x, ∀ k : Fin 4, A x (s k) = decide (k = i) := by
    obtain ⟨x, hx⟩ := shattered {s i} (Finset.singleton_subset_iff.mpr (mem i))
    exact ⟨x, fun k => by
      simpa only [Finset.mem_singleton, inj.eq_iff] using hx (s k) (mem k)⟩
  have pairs (i j : Fin 4) :
      ∃ x, ∀ k : Fin 4, A x (s k) = decide (k = i ∨ k = j) := by
    obtain ⟨x, hx⟩ := shattered {s i, s j}
      (Finset.insert_subset (mem i) (Finset.singleton_subset_iff.mpr (mem j)))
    exact ⟨x, fun k => by
      simpa only [Finset.mem_insert, Finset.mem_singleton, inj.eq_iff] using hx (s k) (mem k)⟩
  exact four_traces_forbidden symm hm hs hp s singles pairs

/-- Every clean link has neighborhood VC dimension at most three. -/
theorem clean_unshattered_four [DecidableEq V] {e : V → V → V → Fin 2}
    (hc : W390LinkVC.CleanLaw e) (p : V)
    (symm : ∀ x y, W390LinkVC.link e p x y = W390LinkVC.link e p y x)
    {S : Finset V} (hcard : 4 ≤ S.card) :
    ¬ W390LinkVC.Shattered (W390LinkVC.link e p) S :=
  four_columns_forbidden symm (W390LinkVC.clean_avoidsMatching hc p)
    (W390LinkVC.clean_avoidsSplit hc p symm) (W390PartitionLink.clean_avoidsPartition hc p symm)
    hcard

end W390FourTrace
