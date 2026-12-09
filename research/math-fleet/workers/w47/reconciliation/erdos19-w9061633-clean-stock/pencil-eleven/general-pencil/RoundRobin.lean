import Mathlib

/-! A cyclic edge coloring used by completed pencils of three-point lines. -/
namespace E19RoundRobin

private theorem mod_of_lt_twice {q x : Nat}
    (bound : x < 2 * q) :
    x % q = if x < q then x else x - q := by
  by_cases small : x < q
  · simp only [small, if_true, Nat.mod_eq_of_lt small]
  · have lower : q ≤ x := by omega
    have remainder : x - q < q := by omega
    simp only [small, if_false]
    rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt remainder]

private theorem add_mod_injective {q x a b : Nat}
    (hx : x < q) (ha : a < q) (hb : b < q)
    (same : (x + a) % q = (x + b) % q) : a = b := by
  have leftBound : x + a < 2 * q := by omega
  have rightBound : x + b < 2 * q := by omega
  rw [mod_of_lt_twice leftBound,
    mod_of_lt_twice rightBound] at same
  split_ifs at same <;> omega

private theorem twice_mod_injective (n : Nat) {a b : Nat}
    (ha : a < 2 * n + 1) (hb : b < 2 * n + 1)
    (same : (2 * a) % (2 * n + 1) = (2 * b) % (2 * n + 1)) :
    a = b := by
  have leftBound : 2 * a < 2 * (2 * n + 1) := by omega
  have rightBound : 2 * b < 2 * (2 * n + 1) := by omega
  rw [mod_of_lt_twice leftBound,
    mod_of_lt_twice rightBound] at same
  split_ifs at same <;> omega

abbrev Tip (n : Nat) := Fin (2 * n + 2)

/-- The last tip is infinity. Every other tip is a residue modulo 2n+1. -/
def color (n : Nat) (a b : Tip n) : Fin (2 * n + 1) :=
  ⟨(if a.val = 2 * n + 1 then 2 * b.val
    else if b.val = 2 * n + 1 then 2 * a.val
    else a.val + b.val) % (2 * n + 1),
    Nat.mod_lt _ (by omega)⟩

theorem color_symm (n : Nat) (a b : Tip n) :
    color n a b = color n b a := by
  apply Fin.ext
  by_cases ha : a.val = 2 * n + 1
  · by_cases hb : b.val = 2 * n + 1 <;>
      simp_all [color, Nat.add_comm]
  · by_cases hb : b.val = 2 * n + 1 <;>
      simp_all [color, Nat.add_comm]

/-- The colors incident to a fixed tip are distinct. -/
theorem neighbor_injective (n : Nat) (a b c : Tip n)
    (ab : a ≠ b) (ac : a ≠ c)
    (same : color n a b = color n a c) : b = c := by
  have abValues : a.val ≠ b.val := fun h => ab (Fin.ext h)
  have acValues : a.val ≠ c.val := fun h => ac (Fin.ext h)
  have boundA := a.isLt
  have boundB := b.isLt
  have boundC := c.isLt
  by_cases ha : a.val = 2 * n + 1
  · have smallB : b.val < 2 * n + 1 := by omega
    have smallC : c.val < 2 * n + 1 := by omega
    have raw : (2 * b.val) % (2 * n + 1) =
        (2 * c.val) % (2 * n + 1) := by
      simpa [color, ha] using congrArg Fin.val same
    exact Fin.ext (twice_mod_injective n smallB smallC raw)
  · have smallA : a.val < 2 * n + 1 := by omega
    by_cases hb : b.val = 2 * n + 1
    · by_cases hc : c.val = 2 * n + 1
      · exact Fin.ext (hb.trans hc.symm)
      · have smallC : c.val < 2 * n + 1 := by omega
        have raw : (a.val + a.val) % (2 * n + 1) =
            (a.val + c.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc, two_mul] using congrArg Fin.val same
        have equalValues := add_mod_injective
          smallA smallA smallC raw
        exact False.elim (ac (Fin.ext equalValues))
    · have smallB : b.val < 2 * n + 1 := by omega
      by_cases hc : c.val = 2 * n + 1
      · have raw : (a.val + b.val) % (2 * n + 1) =
            (a.val + a.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc, two_mul] using congrArg Fin.val same
        have equalValues := add_mod_injective
          smallA smallB smallA raw
        exact False.elim (ab (Fin.ext equalValues.symm))
      · have smallC : c.val < 2 * n + 1 := by omega
        have raw : (a.val + b.val) % (2 * n + 1) =
            (a.val + c.val) % (2 * n + 1) := by
          simpa [color, ha, hb, hc] using congrArg Fin.val same
        exact Fin.ext (add_mod_injective
          smallA smallB smallC raw)

/-- Ordered edges meeting at a tip can share a color only when they agree. -/
theorem meeting_edges_equal (n : Nat) (a b c d : Tip n)
    (ab : a < b) (cd : c < d)
    (meet : a = c ∨ a = d ∨ b = c ∨ b = d)
    (same : color n a b = color n c d) : a = c ∧ b = d := by
  rcases meet with ac | ad | bc | bd
  · subst c
    exact ⟨rfl, neighbor_injective n a b d
      (ne_of_lt ab) (ne_of_lt cd) same⟩
  · subst d
    have reordered : color n a b = color n a c :=
      same.trans (color_symm n c a)
    have equalTips := neighbor_injective n a b c
      (ne_of_lt ab) (ne_of_gt cd) reordered
    have sameValues := congrArg Fin.val equalTips
    omega
  · subst c
    have reordered : color n b a = color n b d :=
      (color_symm n b a).trans same
    have equalTips := neighbor_injective n b a d
      (ne_of_gt ab) (ne_of_lt cd) reordered
    have sameValues := congrArg Fin.val equalTips
    omega
  · subst d
    have reordered : color n b a = color n b c :=
      (color_symm n b a).trans (same.trans (color_symm n c b))
    exact ⟨neighbor_injective n b a c
      (ne_of_gt ab) (ne_of_gt cd) reordered, rfl⟩

/-- Adjoining one common point to distinguished rainbow edges preserves
proper coloring of the resulting pencil completion. -/
theorem pencil_color_proper (n : Nat) (marked : Tip n → Tip n → Prop)
    (rainbow : ∀ a b c d : Tip n, a < b → c < d →
      marked a b → marked c d →
      color n a b = color n c d → a = c ∧ b = d)
    (a b c d : Tip n) (ab : a < b) (cd : c < d)
    (different : a ≠ c ∨ b ≠ d)
    (meet : (a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      (marked a b ∧ marked c d)) :
    color n a b ≠ color n c d := by
  intro same
  have equalEndpoints : a = c ∧ b = d := by
    rcases meet with sharedTip | commonHub
    · exact meeting_edges_equal n a b c d ab cd sharedTip same
    · exact rainbow a b c d ab cd commonHub.1 commonHub.2 same
  rcases different with leftDifferent | rightDifferent
  · exact leftDifferent equalEndpoints.1
  · exact rightDifferent equalEndpoints.2


/-- The lower endpoint of each edge in the odd-spoke matching. -/
def oddLower (k : Nat) (index : Fin (2 * k + 1)) : Tip (2 * k) :=
  ⟨index.val, by have bound := index.isLt; omega⟩

/-- The upper endpoints use the complementary interval and the infinity tip. -/
def oddUpper (k : Nat) (index : Fin (2 * k + 1)) : Tip (2 * k) :=
  ⟨if index.val = 0 then 4 * k + 1 else 2 * k + index.val, by
    have bound := index.isLt
    split_ifs <;> omega⟩

theorem odd_matching_ordered (k : Nat) (index : Fin (2 * k + 1)) :
    oddLower k index < oddUpper k index := by
  change index.val < if index.val = 0 then 4 * k + 1 else 2 * k + index.val
  have bound := index.isLt
  split_ifs <;> omega

theorem odd_matching_color (k : Nat) (index : Fin (2 * k + 1)) :
    (color (2 * k) (oddLower k index) (oddUpper k index)).val =
      if index.val = 0 then 0 else (2 * k + 2 * index.val) % (4 * k + 1) := by
  have modulus : 2 * (2 * k) + 1 = 4 * k + 1 := by omega
  have bound := index.isLt
  dsimp only [color, oddLower, oddUpper]
  rw [modulus]
  by_cases zero : index.val = 0
  · simp [zero]
  · have finite_lower : index.val ≠ 4 * k + 1 := by omega
    have finite_upper : 2 * k + index.val ≠ 4 * k + 1 := by omega
    simp only [zero, if_false, finite_lower, finite_upper]
    congr 1
    omega

private theorem odd_matching_nonzero (k : Nat) (index : Fin (2 * k + 1))
    (positive : index.val ≠ 0) :
    (color (2 * k) (oddLower k index) (oddUpper k index)).val ≠ 0 := by
  rw [odd_matching_color, if_neg positive]
  have bound := index.isLt
  have below_twice : 2 * k + 2 * index.val < 2 * (4 * k + 1) := by omega
  rw [mod_of_lt_twice below_twice]
  split_ifs <;> omega

/-- The explicit perfect matching has pairwise distinct cyclic colors. -/
theorem odd_matching_rainbow (k : Nat) (first second : Fin (2 * k + 1))
    (same : color (2 * k) (oddLower k first) (oddUpper k first) =
      color (2 * k) (oddLower k second) (oddUpper k second)) :
    first = second := by
  by_cases first_zero : first.val = 0
  · by_cases second_zero : second.val = 0
    · exact Fin.ext (first_zero.trans second_zero.symm)
    · have zero_color :
          (color (2 * k) (oddLower k first) (oddUpper k first)).val = 0 := by
        rw [odd_matching_color, if_pos first_zero]
      exact False.elim (odd_matching_nonzero k second second_zero
        ((congrArg Fin.val same).symm.trans zero_color))
  · by_cases second_zero : second.val = 0
    · have zero_color :
          (color (2 * k) (oddLower k second) (oddUpper k second)).val = 0 := by
        rw [odd_matching_color, if_pos second_zero]
      exact False.elim (odd_matching_nonzero k first first_zero
        ((congrArg Fin.val same).trans zero_color))
    · apply Fin.ext
      have first_bound := first.isLt
      have second_bound := second.isLt
      have first_twice : 2 * k + 2 * first.val < 2 * (4 * k + 1) := by omega
      have second_twice : 2 * k + 2 * second.val < 2 * (4 * k + 1) := by omega
      have residues := congrArg Fin.val same
      rw [odd_matching_color, odd_matching_color, if_neg first_zero,
        if_neg second_zero, mod_of_lt_twice first_twice,
        mod_of_lt_twice second_twice] at residues
      split_ifs at residues <;> omega

private theorem odd_upper_above (k : Nat) (index : Fin (2 * k + 1)) :
    2 * k < (oddUpper k index).val := by
  dsimp only [oddUpper]
  split_ifs <;> omega

/-- Every tip occurs on one of the distinguished matching edges. -/
theorem odd_matching_covers (k : Nat) (tip : Tip (2 * k)) :
    ∃ index : Fin (2 * k + 1), tip = oddLower k index ∨ tip = oddUpper k index := by
  have bound := tip.isLt
  by_cases lower : tip.val < 2 * k + 1
  · exact ⟨⟨tip.val, lower⟩, Or.inl (Fin.ext rfl)⟩
  · by_cases infinity : tip.val = 4 * k + 1
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      apply Fin.ext
      simpa only [oddUpper, if_pos rfl] using infinity
    · let index : Fin (2 * k + 1) :=
        ⟨tip.val - 2 * k, by omega⟩
      have nonzero : index.val ≠ 0 := by
        dsimp only [index]
        omega
      refine ⟨index, Or.inr ?_⟩
      apply Fin.ext
      dsimp only [oddUpper]
      rw [if_neg nonzero]
      dsimp only [index]
      omega

/-- Distinct distinguished edges have disjoint tip sets. -/
theorem odd_matching_disjoint (k : Nat) (first second : Fin (2 * k + 1))
    (meet : oddLower k first = oddLower k second ∨
      oddLower k first = oddUpper k second ∨
      oddUpper k first = oddLower k second ∨
      oddUpper k first = oddUpper k second) :
    first = second := by
  have first_bound := first.isLt
  have second_bound := second.isLt
  rcases meet with same_lower | crossing | crossing | same_upper
  · exact Fin.ext (congrArg Fin.val same_lower)
  · have above := odd_upper_above k second
    have equal_values := congrArg Fin.val crossing
    dsimp only [oddLower] at equal_values
    omega
  · have above := odd_upper_above k first
    have equal_values := congrArg Fin.val crossing
    dsimp only [oddLower] at equal_values
    omega
  · apply Fin.ext
    have equal_values := congrArg Fin.val same_upper
    dsimp only [oddUpper] at equal_values
    split_ifs at equal_values <;> omega

def oddMarked (k : Nat) (a b : Tip (2 * k)) : Prop :=
  ∃ index : Fin (2 * k + 1), a = oddLower k index ∧ b = oddUpper k index

/-- Every completed pencil with this explicit odd-spoke labeling has a proper cyclic coloring. -/
theorem odd_pencil_proper (k : Nat) (a b c d : Tip (2 * k))
    (ab : a < b) (cd : c < d) (different : a ≠ c ∨ b ≠ d)
    (meet : (a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      (oddMarked k a b ∧ oddMarked k c d)) :
    color (2 * k) a b ≠ color (2 * k) c d := by
  apply pencil_color_proper (2 * k) (oddMarked k) ?_ a b c d ab cd different meet
  intro first_a first_b second_a second_b _ _ first_marked second_marked same
  obtain ⟨first, rfl, rfl⟩ := first_marked
  obtain ⟨second, rfl, rfl⟩ := second_marked
  have same_index := odd_matching_rainbow k first second same
  subst second
  exact ⟨rfl, rfl⟩

#print axioms color_symm
#print axioms neighbor_injective
#print axioms meeting_edges_equal
#print axioms pencil_color_proper
#print axioms odd_matching_ordered
#print axioms odd_matching_color
#print axioms odd_matching_rainbow
#print axioms odd_matching_covers
#print axioms odd_matching_disjoint
#print axioms odd_pencil_proper
end E19RoundRobin
