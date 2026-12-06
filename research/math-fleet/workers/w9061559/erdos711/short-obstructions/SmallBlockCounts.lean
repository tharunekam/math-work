import Init

/-! Arithmetic consequences of a divisibility row being determined by the gap
between its hits in two neighboring blocks of length at least `n`. -/
namespace DistinctMultipleWindows

private theorem twoBlockTable : ∀ x y : Fin 6,
    x.val + y.val ≤ 5 → 6 ≤ x.val * y.val →
    (x.val = 2 ∧ y.val = 3) ∨ (x.val = 3 ∧ y.val = 2) := by decide

/-- Six different gaps supported on at most five slots force a complete 2 by 3 split. -/
theorem sixRowSplit {x y : Nat} (slots : x + y ≤ 5) (edges : 6 ≤ x*y) :
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) :=
  twoBlockTable ⟨x, by omega⟩ ⟨y, by omega⟩ slots edges

private theorem threeBlockTable : ∀ a b : Fin 10,
    min 9 (a.val*b.val) ≤ 2*a.val+b.val := by decide

/-- With three adjacent blocks and at most nine rows, the two adjacent product
bounds already imply Hall's neighbor-count inequality. -/
theorem threeBlockBound {rows left middle right : Nat} (small : rows ≤ 9)
    (first : rows ≤ left * middle) (second : rows ≤ right * middle) :
    rows ≤ left + middle + right := by
  by_cases enough : rows ≤ left + middle + right
  · exact enough
  let side := min left right
  have leftSmall : left < 10 := by omega
  have rightSmall : right < 10 := by omega
  have midSmall : middle < 10 := by omega
  have sideSmall : side < 10 := by dsimp [side]; omega
  have product : rows ≤ side * middle := by
    dsimp [side]
    by_cases comparison : left ≤ right
    · simpa [Nat.min_eq_left comparison] using first
    · simpa [Nat.min_eq_right (by omega : right ≤ left)] using second
  have combine := threeBlockTable ⟨side,sideSmall⟩ ⟨middle,midSmall⟩
  change min 9 (side * middle) ≤ 2 * side + middle at combine
  have bounded : rows ≤ min 9 (side * middle) := by omega
  have total : 2 * side + middle ≤ left + middle + right := by dsimp [side]; omega
  exact Nat.le_trans bounded (Nat.le_trans combine total)

#print axioms sixRowSplit
#print axioms threeBlockBound
end DistinctMultipleWindows
