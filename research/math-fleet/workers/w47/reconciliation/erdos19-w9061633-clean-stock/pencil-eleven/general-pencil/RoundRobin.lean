import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-! A cyclic edge coloring used by completed pencils of three-point lines. -/
namespace E19RoundRobin

set_option maxRecDepth 65000
set_option maxHeartbeats 0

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


/-- A three-cycle removes the repeated hub color when the number of spokes is even. -/
def evenRotate (k : Nat) (index : Fin (2 * k + 6)) : Fin (2 * k + 6) :=
  ⟨if index.val = k + 3 then k + 4
    else if index.val = k + 4 then k + 5
    else if index.val = k + 5 then k + 3 else index.val, by
      have bound := index.isLt
      split_ifs <;> omega⟩

private theorem evenRotate_injective (k : Nat) :
    Function.Injective (evenRotate k) := by
  intro first second same
  apply Fin.ext
  have equal_values := congrArg Fin.val same
  dsimp only [evenRotate] at equal_values
  split_ifs at equal_values <;> omega

private theorem evenRotate_zero (k : Nat) (index : Fin (2 * k + 6)) :
    (evenRotate k index).val = 0 ↔ index.val = 0 := by
  dsimp only [evenRotate]
  split_ifs <;> omega

def evenLower (k : Nat) (index : Fin (2 * k + 6)) : Tip (2 * k + 5) :=
  ⟨index.val, by have bound := index.isLt; omega⟩

def evenUpper (k : Nat) (index : Fin (2 * k + 6)) : Tip (2 * k + 5) :=
  ⟨if index.val = 0 then 4 * k + 11 else 2 * k + 5 + (evenRotate k index).val, by
    have bound := (evenRotate k index).isLt
    split_ifs <;> omega⟩

theorem even_matching_ordered (k : Nat) (index : Fin (2 * k + 6)) :
    evenLower k index < evenUpper k index := by
  have bound := index.isLt
  change index.val < if index.val = 0 then 4 * k + 11
    else 2 * k + 5 + (evenRotate k index).val
  dsimp only [evenRotate]
  split_ifs <;> omega

private theorem even_matching_raw (k : Nat) (index : Fin (2 * k + 6)) :
    (color (2 * k + 5) (evenLower k index) (evenUpper k index)).val =
      if index.val = 0 then 0
      else (index.val + 2 * k + 5 + (evenRotate k index).val) % (4 * k + 11) := by
  have modulus : 2 * (2 * k + 5) + 1 = 4 * k + 11 := by omega
  have bound := index.isLt
  have rotated_bound := (evenRotate k index).isLt
  dsimp only [color, evenLower, evenUpper]
  rw [modulus]
  by_cases zero : index.val = 0
  · simp [zero]
  · have finite_lower : index.val ≠ 4 * k + 11 := by omega
    have finite_upper : 2 * k + 5 + (evenRotate k index).val ≠ 4 * k + 11 := by omega
    simp only [zero, if_false, finite_lower, finite_upper]
    congr 1
    omega

theorem even_matching_color (k : Nat) (index : Fin (2 * k + 6)) :
    (color (2 * k + 5) (evenLower k index) (evenUpper k index)).val =
      if index.val = 0 then 0
      else if index.val = k + 3 then 1
      else if index.val = k + 4 then 3
      else if index.val = k + 5 then 2
      else if index.val < k + 3 then 2 * index.val + 2 * k + 5
      else 2 * index.val - 2 * k - 6 := by
  rw [even_matching_raw]
  by_cases zero : index.val = 0
  · simp only [zero, if_true]
  · rw [if_neg zero, if_neg zero]
    have bound := index.isLt
    have rotated_bound := (evenRotate k index).isLt
    have below_twice :
        index.val + 2 * k + 5 + (evenRotate k index).val < 2 * (4 * k + 11) := by omega
    rw [mod_of_lt_twice below_twice]
    dsimp only [evenRotate]
    split_ifs <;> omega

/-- The three-cycle gives a rainbow matching for every even number of spokes at least six. -/
theorem even_matching_rainbow (k : Nat) (first second : Fin (2 * k + 6))
    (same : color (2 * k + 5) (evenLower k first) (evenUpper k first) =
      color (2 * k + 5) (evenLower k second) (evenUpper k second)) :
    first = second := by
  apply Fin.ext
  have first_bound := first.isLt
  have second_bound := second.isLt
  have equal_values := congrArg Fin.val same
  rw [even_matching_color, even_matching_color] at equal_values
  split_ifs at equal_values <;> omega

private theorem even_upper_above (k : Nat) (index : Fin (2 * k + 6)) :
    2 * k + 5 < (evenUpper k index).val := by
  dsimp only [evenUpper]
  split_ifs with zero
  · omega
  · have rotated_nonzero : (evenRotate k index).val ≠ 0 :=
      fun impossible => zero ((evenRotate_zero k index).mp impossible)
    omega

theorem even_matching_covers (k : Nat) (tip : Tip (2 * k + 5)) :
    ∃ index : Fin (2 * k + 6), tip = evenLower k index ∨ tip = evenUpper k index := by
  have bound := tip.isLt
  by_cases lower : tip.val < 2 * k + 6
  · exact ⟨⟨tip.val, lower⟩, Or.inl (Fin.ext rfl)⟩
  · by_cases infinity : tip.val = 4 * k + 11
    · refine ⟨⟨0, by omega⟩, Or.inr ?_⟩
      apply Fin.ext
      simpa only [evenUpper, if_pos rfl] using infinity
    · let rotated : Fin (2 * k + 6) := ⟨tip.val - (2 * k + 5), by omega⟩
      have surjective : Function.Surjective (evenRotate k) :=
        Finite.surjective_of_injective (evenRotate_injective k)
      obtain ⟨index, rotation⟩ := surjective rotated
      have nonzero : index.val ≠ 0 := by
        intro zero
        have rotated_zero := (evenRotate_zero k index).mpr zero
        have equal_values := congrArg Fin.val rotation
        dsimp only [rotated] at equal_values
        omega
      refine ⟨index, Or.inr ?_⟩
      apply Fin.ext
      dsimp only [evenUpper]
      rw [if_neg nonzero, rotation]
      dsimp only [rotated]
      omega

theorem even_matching_disjoint (k : Nat) (first second : Fin (2 * k + 6))
    (meet : evenLower k first = evenLower k second ∨
      evenLower k first = evenUpper k second ∨
      evenUpper k first = evenLower k second ∨
      evenUpper k first = evenUpper k second) :
    first = second := by
  have first_bound := first.isLt
  have second_bound := second.isLt
  rcases meet with same_lower | crossing | crossing | same_upper
  · exact Fin.ext (congrArg Fin.val same_lower)
  · have above := even_upper_above k second
    have equal_values := congrArg Fin.val crossing
    dsimp only [evenLower] at equal_values
    omega
  · have above := even_upper_above k first
    have equal_values := congrArg Fin.val crossing
    dsimp only [evenLower] at equal_values
    omega
  · have equal_values := congrArg Fin.val same_upper
    have first_rotated_bound := (evenRotate k first).isLt
    have second_rotated_bound := (evenRotate k second).isLt
    dsimp only [evenUpper] at equal_values
    by_cases first_zero : first.val = 0
    · by_cases second_zero : second.val = 0
      · exact Fin.ext (first_zero.trans second_zero.symm)
      · simp only [first_zero, second_zero, if_true, if_false] at equal_values
        omega
    · by_cases second_zero : second.val = 0
      · simp only [first_zero, second_zero, if_true, if_false] at equal_values
        omega
      · simp only [first_zero, second_zero, if_false] at equal_values
        apply evenRotate_injective k
        apply Fin.ext
        omega

def evenMarked (k : Nat) (a b : Tip (2 * k + 5)) : Prop :=
  ∃ index : Fin (2 * k + 6), a = evenLower k index ∧ b = evenUpper k index

theorem even_pencil_proper (k : Nat) (a b c d : Tip (2 * k + 5))
    (ab : a < b) (cd : c < d) (different : a ≠ c ∨ b ≠ d)
    (meet : (a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      (evenMarked k a b ∧ evenMarked k c d)) :
    color (2 * k + 5) a b ≠ color (2 * k + 5) c d := by
  apply pencil_color_proper (2 * k + 5) (evenMarked k) ?_ a b c d ab cd different meet
  intro first_a first_b second_a second_b _ _ first_marked second_marked same
  obtain ⟨first, rfl, rfl⟩ := first_marked
  obtain ⟨second, rfl, rfl⟩ := second_marked
  have same_index := even_matching_rainbow k first second same
  subst second
  exact ⟨rfl, rfl⟩

def fourLower : Fin 4 → Tip 3 := ![0, 1, 2, 4]
def fourUpper : Fin 4 → Tip 3 := ![7, 3, 6, 5]

theorem four_matching_checked :
    (∀ index : Fin 4, fourLower index < fourUpper index) ∧
    (∀ tip : Tip 3, ∃ index : Fin 4, tip = fourLower index ∨ tip = fourUpper index) ∧
    (∀ first second : Fin 4,
      (fourLower first = fourLower second ∨ fourLower first = fourUpper second ∨
        fourUpper first = fourLower second ∨ fourUpper first = fourUpper second) →
      first = second) ∧
    (∀ first second : Fin 4,
      color 3 (fourLower first) (fourUpper first) =
        color 3 (fourLower second) (fourUpper second) → first = second) := by
  decide +kernel

def fourMarked (a b : Tip 3) : Prop :=
  ∃ index : Fin 4, a = fourLower index ∧ b = fourUpper index

theorem four_pencil_proper (a b c d : Tip 3)
    (ab : a < b) (cd : c < d) (different : a ≠ c ∨ b ≠ d)
    (meet : (a = c ∨ a = d ∨ b = c ∨ b = d) ∨
      (fourMarked a b ∧ fourMarked c d)) :
    color 3 a b ≠ color 3 c d := by
  apply pencil_color_proper 3 fourMarked ?_ a b c d ab cd different meet
  intro first_a first_b second_a second_b _ _ first_marked second_marked same
  obtain ⟨first, rfl, rfl⟩ := first_marked
  obtain ⟨second, rfl, rfl⟩ := second_marked
  have same_index := four_matching_checked.2.2.2 first second same
  subst second
  exact ⟨rfl, rfl⟩


/-- An ordered perfect matching whose distinguished edges have different colors. -/
abbrev RainbowMatching (n : Nat) (lower upper : Fin (n + 1) → Tip n) : Prop :=
  (∀ index, lower index < upper index) ∧
  (∀ tip, ∃ index, tip = lower index ∨ tip = upper index) ∧
  (∀ first second,
    (lower first = lower second ∨ lower first = upper second ∨
      upper first = lower second ∨ upper first = upper second) → first = second) ∧
  (∀ first second,
    color n (lower first) (upper first) = color n (lower second) (upper second) →
      first = second)

/-- A rainbow perfect matching exists for every spoke count except two. -/
theorem rainbow_matching_exists (n : Nat) (excluded : n ≠ 1) :
    ∃ lower upper : Fin (n + 1) → Tip n, RainbowMatching n lower upper := by
  by_cases even : n % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = 2 * k := ⟨n / 2, by omega⟩
    exact ⟨oddLower k, oddUpper k, odd_matching_ordered k,
      odd_matching_covers k, odd_matching_disjoint k, odd_matching_rainbow k⟩
  · by_cases four : n = 3
    · subst n
      exact ⟨fourLower, fourUpper, four_matching_checked⟩
    · obtain ⟨k, rfl⟩ : ∃ k : Nat, n = 2 * k + 5 :=
        ⟨(n - 5) / 2, by omega⟩
      exact ⟨evenLower k, evenUpper k, even_matching_ordered k,
        even_matching_covers k, even_matching_disjoint k, even_matching_rainbow k⟩

/-- The matching construction supplies a proper coloring of every ordered line intersection. -/
theorem completed_pencil_coloring (n : Nat) (excluded : n ≠ 1) :
    ∃ lower upper : Fin (n + 1) → Tip n,
      RainbowMatching n lower upper ∧
      ∀ a b c d : Tip n, a < b → c < d → (a ≠ c ∨ b ≠ d) →
        ((a = c ∨ a = d ∨ b = c ∨ b = d) ∨
          ((∃ index, a = lower index ∧ b = upper index) ∧
            (∃ index, c = lower index ∧ d = upper index))) →
        color n a b ≠ color n c d := by
  obtain ⟨lower, upper, matching⟩ := rainbow_matching_exists n excluded
  refine ⟨lower, upper, matching, ?_⟩
  intro a b c d ab cd different meet
  apply pencil_color_proper n
    (fun first second => ∃ index, first = lower index ∧ second = upper index)
    ?_ a b c d ab cd different meet
  intro first_a first_b second_a second_b _ _ first_marked second_marked same
  obtain ⟨first, rfl, rfl⟩ := first_marked
  obtain ⟨second, rfl, rfl⟩ := second_marked
  have same_index := matching.2.2.2 first second same
  subst second
  exact ⟨rfl, rfl⟩

/-- A tip star forces at least 2n+1 colors in every proper coloring. -/
theorem color_count_lower_bound (n count : Nat)
    (assignment : Tip n → Tip n → Fin count)
    (proper_at_tip : ∀ first second tip : Tip n,
      first < tip → second < tip → first ≠ second →
      assignment first tip ≠ assignment second tip) :
    2 * n + 1 ≤ count := by
  let top : Tip n := ⟨2 * n + 1, by omega⟩
  let lower : Fin (2 * n + 1) → Tip n :=
    fun index => ⟨index.val, by have bound := index.isLt; omega⟩
  let colors : Fin (2 * n + 1) → Fin count :=
    fun index => assignment (lower index) top
  have injective : Function.Injective colors := by
    intro first second same
    by_contra different
    have first_below : lower first < top := first.isLt
    have second_below : lower second < top := second.isLt
    have distinct_tips : lower first ≠ lower second := by
      intro equal
      apply different
      exact Fin.ext (congrArg Fin.val equal)
    exact proper_at_tip (lower first) (lower second) top
      first_below second_below distinct_tips same
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective colors injective


/-- The two-spoke case has no rainbow matching in the three-color factorization. -/
theorem two_spokes_no_rainbow :
    ¬ ∃ lower upper : Fin 2 → Tip 1, RainbowMatching 1 lower upper := by
  decide +kernel

abbrev twoMarked (a b : Tip 1) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 2 ∧ b = 3)

def twoColor (a b : Tip 1) : Fin 4 :=
  if a = 0 ∧ b = 1 then 0
  else if a = 2 ∧ b = 3 then 1
  else if (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) then 2 else 3

theorem two_pencil_proper :
    ∀ a b c d : Tip 1, a < b → c < d → (a ≠ c ∨ b ≠ d) →
      ((a = c ∨ a = d ∨ b = c ∨ b = d) ∨ (twoMarked a b ∧ twoMarked c d)) →
      twoColor a b ≠ twoColor c d := by
  decide +kernel

private def twoCliqueLower : Fin 4 → Tip 1 := ![0, 2, 0, 0]
private def twoCliqueUpper : Fin 4 → Tip 1 := ![1, 3, 2, 3]

private theorem two_clique_checked :
    ∀ first second : Fin 4, first ≠ second →
      twoCliqueLower first < twoCliqueUpper first ∧
      twoCliqueLower second < twoCliqueUpper second ∧
      (twoCliqueLower first ≠ twoCliqueLower second ∨
        twoCliqueUpper first ≠ twoCliqueUpper second) ∧
      ((twoCliqueLower first = twoCliqueLower second ∨
        twoCliqueLower first = twoCliqueUpper second ∨
        twoCliqueUpper first = twoCliqueLower second ∨
        twoCliqueUpper first = twoCliqueUpper second) ∨
        (twoMarked (twoCliqueLower first) (twoCliqueUpper first) ∧
          twoMarked (twoCliqueLower second) (twoCliqueUpper second))) := by
  decide +kernel

/-- Four mutually intersecting completed lines force four colors for two spokes. -/
theorem two_pencil_lower_bound (count : Nat)
    (assignment : Tip 1 → Tip 1 → Fin count)
    (proper : ∀ a b c d : Tip 1,
      a < b → c < d → (a ≠ c ∨ b ≠ d) →
      ((a = c ∨ a = d ∨ b = c ∨ b = d) ∨ (twoMarked a b ∧ twoMarked c d)) →
      assignment a b ≠ assignment c d) :
    4 ≤ count := by
  let colors : Fin 4 → Fin count :=
    fun index => assignment (twoCliqueLower index) (twoCliqueUpper index)
  have injective : Function.Injective colors := by
    intro first second same
    by_contra different
    obtain ⟨first_ordered, second_ordered, distinct, meet⟩ :=
      two_clique_checked first second different
    exact proper (twoCliqueLower first) (twoCliqueUpper first)
      (twoCliqueLower second) (twoCliqueUpper second)
      first_ordered second_ordered distinct meet same
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective colors injective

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
#print axioms even_matching_ordered
#print axioms even_matching_color
#print axioms even_matching_rainbow
#print axioms even_matching_covers
#print axioms even_matching_disjoint
#print axioms even_pencil_proper
#print axioms four_matching_checked
#print axioms four_pencil_proper
#print axioms rainbow_matching_exists
#print axioms completed_pencil_coloring
#print axioms color_count_lower_bound
#print axioms two_spokes_no_rainbow
#print axioms two_pencil_proper
#print axioms two_pencil_lower_bound
end E19RoundRobin
