import W34Signed

/-!
# Signed overlap rigidity for proper shifted triple pairs

These finite lemmas derive the signed-packing intersection condition from the
exact repeated-multiset B3 predicate. They do not assert an energy or density
bound.
-/

open scoped BigOperators

namespace W34SignedPacking

open W34Signed

theorem disjoint_parts_eq_of_cross_sum
    {A U V U' V' : Finset ℕ} (hB3 : IsB3 A)
    (hUA : U ⊆ A) (hVA : V ⊆ A)
    (hU'A : U' ⊆ A) (hV'A : V' ⊆ A)
    (hUV : Disjoint U V)
    (hcU : U.card = U'.card)
    (hcLeft : U.card + V'.card = 3)
    (hcRight : U'.card + V.card = 3)
    (hsum : U.sum id + V'.sum id =
      U'.sum id + V.sum id) :
    U = U' ∧ V = V' := by
  have hm : U.val + V'.val = U'.val + V.val := by
    apply hB3
    · simpa only [Multiset.card_add, Finset.card_val] using hcLeft
    · simpa only [Multiset.card_add, Finset.card_val] using hcRight
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hUA hx
      · exact hV'A hx
    · intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact hU'A hx
      · exact hVA hx
    · simpa only [Multiset.sum_add, Finset.sum_val] using hsum
  have hsub : U ⊆ U' := by
    intro x hx
    have hxm : x ∈ U.val + V'.val := Multiset.mem_add.mpr (Or.inl hx)
    rw [hm] at hxm
    rcases Multiset.mem_add.mp hxm with hx' | hxV
    · exact hx'
    · exact ((Finset.disjoint_left.mp hUV) hx hxV).elim
  have hUeq : U = U' :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hVval : V'.val = V.val := by
    rw [hUeq] at hm
    exact add_left_cancel hm
  refine ⟨hUeq, ?_⟩
  apply Finset.ext
  intro x
  change x ∈ V.val ↔ x ∈ V'.val
  rw [hVval]

theorem blocks_eq_of_shared_card_three
    {A P Q P' Q' I J : Finset ℕ} (hB3 : IsB3 A)
    (hPA : P ⊆ A) (hQA : Q ⊆ A)
    (hP'A : P' ⊆ A) (hQ'A : Q' ⊆ A)
    (hPQ : Disjoint P Q)
    (hcP : P.card = 3) (hcQ : Q.card = 3)
    (hcP' : P'.card = 3) (hcQ' : Q'.card = 3)
    (hIP : I ⊆ P) (hIP' : I ⊆ P')
    (hJQ : J ⊆ Q) (hJQ' : J ⊆ Q')
    (hcIJ : I.card + J.card = 3)
    (hsum : P.sum id + Q'.sum id =
      P'.sum id + Q.sum id) :
    P = P' ∧ Q = Q' := by
  have hcPI := Finset.card_sdiff_add_card_eq_card hIP
  have hcP'I := Finset.card_sdiff_add_card_eq_card hIP'
  have hcQJ := Finset.card_sdiff_add_card_eq_card hJQ
  have hcQ'J := Finset.card_sdiff_add_card_eq_card hJQ'
  have hsPI := Finset.sum_sdiff (f := id) hIP
  have hsP'I := Finset.sum_sdiff (f := id) hIP'
  have hsQJ := Finset.sum_sdiff (f := id) hJQ
  have hsQ'J := Finset.sum_sdiff (f := id) hJQ'
  change (P \ I).sum id + I.sum id = P.sum id at hsPI
  change (P' \ I).sum id + I.sum id = P'.sum id at hsP'I
  change (Q \ J).sum id + J.sum id = Q.sum id at hsQJ
  change (Q' \ J).sum id + J.sum id = Q'.sum id at hsQ'J
  have hresidual :
      (P \ I).sum id + (Q' \ J).sum id =
        (P' \ I).sum id + (Q \ J).sum id := by
    omega
  have hdisj : Disjoint (P \ I) (Q \ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.disjoint_left.mp hPQ)
      (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1
  obtain ⟨hPdiff, hQdiff⟩ :=
    disjoint_parts_eq_of_cross_sum (U := P \ I) (V := Q \ J)
      (U' := P' \ I) (V' := Q' \ J) hB3
      (fun x hx => hPA (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hQA (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hP'A (Finset.mem_sdiff.mp hx).1)
      (fun x hx => hQ'A (Finset.mem_sdiff.mp hx).1)
      hdisj (by omega) (by omega) (by omega) hresidual
  have hPsub : P ⊆ P' := by
    intro x hx
    by_cases hxI : x ∈ I
    · exact hIP' hxI
    · have hxDiff : x ∈ P \ I := Finset.mem_sdiff.mpr ⟨hx, hxI⟩
      rw [hPdiff] at hxDiff
      exact (Finset.mem_sdiff.mp hxDiff).1
  have hQsub : Q ⊆ Q' := by
    intro x hx
    by_cases hxJ : x ∈ J
    · exact hJQ' hxJ
    · have hxDiff : x ∈ Q \ J := Finset.mem_sdiff.mpr ⟨hx, hxJ⟩
      rw [hQdiff] at hxDiff
      exact (Finset.mem_sdiff.mp hxDiff).1
  exact ⟨Finset.eq_of_subset_of_card_le hPsub (by omega),
    Finset.eq_of_subset_of_card_le hQsub (by omega)⟩

theorem signed_intersection_le_two
    {A P Q P' Q' : Finset ℕ} (hB3 : IsB3 A)
    (hPA : P ⊆ A) (hQA : Q ⊆ A)
    (hP'A : P' ⊆ A) (hQ'A : Q' ⊆ A)
    (hPQ : Disjoint P Q)
    (hcP : P.card = 3) (hcQ : Q.card = 3)
    (hcP' : P'.card = 3) (hcQ' : Q'.card = 3)
    (hsum : P.sum id + Q'.sum id =
      P'.sum id + Q.sum id)
    (hne : P ≠ P' ∨ Q ≠ Q') :
    (P ∩ P').card + (Q ∩ Q').card ≤ 2 := by
  by_contra hlarge
  have hcI : (P ∩ P').card ≤ 3 := by
    calc
      _ ≤ P.card := Finset.card_le_card Finset.inter_subset_left
      _ = 3 := hcP
  have hchoose : 3 - (P ∩ P').card ≤ (Q ∩ Q').card := by omega
  obtain ⟨J, hJsub, hcJ⟩ := Finset.exists_subset_card_eq hchoose
  obtain ⟨hP, hQ⟩ :=
    blocks_eq_of_shared_card_three hB3 hPA hQA hP'A hQ'A hPQ
      hcP hcQ hcP' hcQ'
      Finset.inter_subset_left Finset.inter_subset_right
      (fun x hx => (Finset.mem_inter.mp (hJsub hx)).1)
      (fun x hx => (Finset.mem_inter.mp (hJsub hx)).2)
      (by omega) hsum
  rcases hne with hne | hne
  · exact hne hP
  · exact hne hQ

end W34SignedPacking
