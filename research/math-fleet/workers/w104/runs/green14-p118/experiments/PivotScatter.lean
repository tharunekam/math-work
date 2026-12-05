import PackedOffsets

namespace Green14Parallel

/-- Read one independently chosen row in each lane into row zero. -/
theorem gather_at_pivot (word w l rows : Nat) (data : List (Nat × Nat))
    (lane : l < w) (pos : 0 < rows) (bounded : ∀ d ∈ data, d.2 < 2^w)
    (cut : ∀ i, rows ≤ i → readLane word w l i = false) :
    readLane (barrel rightStep w (makePlanes w rows data) word) w l 0 =
      readLane word w l (inputOffset l data) := by
  simpa using packed_right word w l rows 0 data lane pos bounded cut

/-- A selected input lane in row zero sets exactly its chosen row. -/
theorem scatter_at_pivot (mask w l rows q : Nat) (data : List (Nat × Nat))
    (lane : l < w) (inside : q < rows) (boundMask : mask < 2^w)
    (bounded : ∀ d ∈ data, d.2 < 2^w) :
    readLane (barrel leftStep w (makePlanes w rows data) (repeatRows mask w 1)) w l q =
      (decide (q = inputOffset l data) && mask.testBit l) := by
  rw [packed_left _ _ _ _ _ _ lane inside bounded]
  by_cases small : q < inputOffset l data
  · have neq : q ≠ inputOffset l data := Nat.ne_of_lt small
    simp [small, neq]
  · rw [if_neg small, repeatRows_read _ _ _ _ _ lane boundMask]
    have zero : (q - inputOffset l data < 1) ↔ q = inputOffset l data := by omega
    simp [zero]

#print axioms gather_at_pivot
#print axioms scatter_at_pivot
end Green14Parallel
