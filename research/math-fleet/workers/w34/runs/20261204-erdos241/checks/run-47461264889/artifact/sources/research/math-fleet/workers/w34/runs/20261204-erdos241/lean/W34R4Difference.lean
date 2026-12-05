import W34R4Interval

open scoped BigOperators

namespace W34R4Difference

open W34Signed W34SignedFiber W34R4Interval

abbrev Triple := (ℕ × ℕ) × ℕ

theorem tripleFiber_eq_pair
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℤ}
    (hx : ∀ n ∈ A, x ≠ (n : ℤ))
    {a b c : ℕ} (habc : ((a, b), c) ∈ tripleFiber A x) :
    tripleFiber A x = {((a, b), c), ((b, a), c)} := by
  apply le_antisymm
  · exact tripleFiber_subset_pair hB3 hx habc
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact habc
    · rcases mem_tripleFiber.mp habc with ⟨ha, hb, hc, hval⟩
      dsimp only at hval
      apply mem_tripleFiber.mpr
      exact ⟨hb, ha, hc, by dsimp only; omega⟩

theorem tripleFiber_at_member_eq
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℕ} (hx : x ∈ A) :
    tripleFiber A (x : ℤ) =
      A.image (fun r : ℕ => ((x, r), r)) ∪
        A.image (fun r : ℕ => ((r, x), r)) := by
  ext p
  constructor
  · intro hp
    rcases p with ⟨⟨a, b⟩, c⟩
    rcases mem_tripleFiber.mp hp with ⟨ha, hb, hc, hval⟩
    dsimp only at hval
    have hsum : a + b = x + c := by omega
    have hpair := W34Difference.pair_sum_unique hB3 ha hb hx hc hsum
    apply Finset.mem_union.mpr
    rcases pair_eq_cases hpair with ⟨hax, hbc⟩ | ⟨hac, hbx⟩
    · left
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      cases hax
      cases hbc
      rfl
    · right
      refine Finset.mem_image.mpr ⟨c, hc, ?_⟩
      cases hac
      cases hbx
      rfl
  · intro hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      apply mem_tripleFiber.mpr
      exact ⟨hx, hr, hr, by dsimp only; omega⟩
    · rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩
      apply mem_tripleFiber.mpr
      exact ⟨hr, hx, hr, by dsimp only; omega⟩

theorem card_tripleFiber_at_member
    {A : Finset ℕ} (hB3 : IsB3 A) {x : ℕ} (hx : x ∈ A) :
    (tripleFiber A (x : ℤ)).card = 2 * A.card - 1 := by
  let L : Finset Triple := A.image (fun r : ℕ => ((x, r), r))
  let R : Finset Triple := A.image (fun r : ℕ => ((r, x), r))
  have hL : L.card = A.card := by
    dsimp only [L]
    apply Finset.card_image_of_injective
    intro r s h
    exact congrArg (fun p : Triple => p.2) h
  have hR : R.card = A.card := by
    dsimp only [R]
    apply Finset.card_image_of_injective
    intro r s h
    exact congrArg (fun p : Triple => p.2) h
  have hEq : tripleFiber A (x : ℤ) = L ∪ R := tripleFiber_at_member_eq hB3 hx
  have hinter : L ∩ R = {((x, x), x)} := by
    ext p
    constructor
    · intro hp
      rcases Finset.mem_inter.mp hp with ⟨hpL, hpR⟩
      rcases Finset.mem_image.mp hpL with ⟨r, hr, hrp⟩
      rcases Finset.mem_image.mp hpR with ⟨s, hs, hsp⟩
      have heq : ((x, r), r) = ((s, x), s) := hrp.trans hsp.symm
      have hrs : r = s := congrArg (fun q : Triple => q.2) heq
      have hxs : x = s := congrArg (fun q : Triple => q.1.1) heq
      have hrx : r = x := hrs.trans hxs.symm
      apply Finset.mem_singleton.mpr
      calc
        p = ((x, r), r) := hrp.symm
        _ = ((x, x), x) := by rw [hrx]
    · intro hp
      rcases Finset.mem_singleton.mp hp with rfl
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩
  have hcard := Finset.card_union_add_card_inter L R
  rw [← hEq, hinter, Finset.card_singleton, hL, hR] at hcard
  omega

theorem alpha_eq_tripleFiber_card
    {A : Finset ℕ} {t : ℤ} {x : ℕ} (hx : x ∈ A) :
    alpha A t x = (tripleFiber A ((x : ℤ) - t)).card := by
  change ((quadFiber A t).filter (fun p : Quad => p.1.1 = x)).card = _
  refine Finset.card_nbij'
    (fun p : Quad => (p.2, p.1.2))
    (fun r : Triple => ((x, r.2), r.1)) ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpF, hfirst⟩
    rcases mem_quadFiber.mp hpF with ⟨ha, hb, hc, hd, hval⟩
    apply mem_tripleFiber.mpr
    exact ⟨hc, hd, hb, by dsimp only; omega⟩
  · intro r hr
    rcases mem_tripleFiber.mp hr with ⟨hc, hd, hb, hval⟩
    apply Finset.mem_filter.mpr
    constructor
    · apply mem_quadFiber.mpr
      exact ⟨hx, hb, hc, hd, by dsimp only; omega⟩
    · rfl
  · intro p hp
    have hfirst := (Finset.mem_filter.mp hp).2
    apply Prod.ext
    · apply Prod.ext
      · exact hfirst.symm
      · rfl
    · rfl
  · rintro ⟨⟨c, d⟩, b⟩ hr
    rfl

theorem r4_zero
    {A : Finset ℕ} (hB3 : IsB3 A) :
    r4 A 0 = 2 * A.card ^ 2 - A.card := by
  have hsum : r4 A 0 = A.card * (2 * A.card - 1) := by
    rw [← alpha_sum]
    apply Finset.sum_const_nat
    intro x hx
    rw [alpha_eq_tripleFiber_card hx]
    simpa using card_tripleFiber_at_member hB3 hx
  rw [hsum, Nat.mul_sub_left_distrib]
  simp [pow_two, Nat.mul_assoc, Nat.mul_comm]

theorem alpha_at_difference
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) :
    alpha A ((a : ℤ) - (b : ℤ)) a = 2 * A.card - 1 := by
  rw [alpha_eq_tripleFiber_card ha]
  have hshift : (a : ℤ) - ((a : ℤ) - (b : ℤ)) = (b : ℤ) := by omega
  rw [hshift]
  exact card_tripleFiber_at_member hB3 hb

theorem alpha_at_difference_other
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b x : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b)
    (hx : x ∈ A) (hxa : x ≠ a) :
    alpha A ((a : ℤ) - (b : ℤ)) x = if x = b then 1 else 2 := by
  have hout : ∀ n ∈ A, (x : ℤ) - ((a : ℤ) - (b : ℤ)) ≠ (n : ℤ) := by
    intro n hn heq
    have hne := signedTriple_ne_mem hB3 hx hb ha hn (Ne.symm hxa) hab
    apply hne
    omega
  have hanchor :
      ((x, b), a) ∈ tripleFiber A ((x : ℤ) - ((a : ℤ) - (b : ℤ))) := by
    apply mem_tripleFiber.mpr
    exact ⟨hx, hb, ha, by dsimp only; omega⟩
  rw [alpha_eq_tripleFiber_card hx, tripleFiber_eq_pair hB3 hout hanchor]
  by_cases hxb : x = b
  · subst x
    simp
  · rw [if_neg hxb]
    apply Finset.card_pair
    intro heq
    exact hxb (congrArg (fun p : Triple => p.1.1) heq)

theorem r4_at_nonzero_difference
    {A : Finset ℕ} (hB3 : IsB3 A)
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    r4 A ((a : ℤ) - (b : ℤ)) = 4 * A.card - 4 := by
  let t : ℤ := (a : ℤ) - (b : ℤ)
  have hAlphaA : alpha A t a = 2 * A.card - 1 :=
    alpha_at_difference hB3 ha hb
  have hAlphaB : alpha A t b = 1 := by
    simpa using alpha_at_difference_other hB3 ha hb hab hb (Ne.symm hab)
  have hbErase : b ∈ A.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
  have hRest :
      (∑ x ∈ (A.erase a).erase b, alpha A t x) =
        2 * ((A.erase a).erase b).card := by
    rw [Nat.mul_comm]
    apply Finset.sum_const_nat
    intro x hx
    rcases Finset.mem_erase.mp hx with ⟨hxb, hxErase⟩
    rcases Finset.mem_erase.mp hxErase with ⟨hxa, hxA⟩
    simpa [hxb] using alpha_at_difference_other hB3 ha hb hab hxA hxa
  have hs0 := Finset.sum_erase_add A (alpha A t) ha
  have hs1 := Finset.sum_erase_add (A.erase a) (alpha A t) hbErase
  have hc0 := Finset.card_erase_add_one ha
  have hc1 := Finset.card_erase_add_one hbErase
  have htotal := alpha_sum A t
  change r4 A t = 4 * A.card - 4
  omega

theorem r4_of_mem_difference
    {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ}
    (ht : t ∈ W34Difference.differenceSet A) (ht0 : t ≠ 0) :
    r4 A t = 4 * A.card - 4 := by
  rcases W34Difference.mem_differenceSet.mp ht with ⟨a, ha, b, hb, habVal⟩
  have hab : a ≠ b := by
    intro h
    subst b
    apply ht0
    omega
  rw [← habVal]
  exact r4_at_nonzero_difference hB3 ha hb hab

end W34R4Difference
