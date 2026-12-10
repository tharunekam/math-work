/-- Enumerate the nonzero bits in ascending order, skipping whole zero runs. -/
def sparseIndices : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, bits =>
    if bits = 0 then [] else
      let i := bits.log2
      sparseIndices fuel (bits % 2^i) ++ [i]

private theorem trimRange (bits n k : Nat) (hk : k ≤ n)
    (high : ∀ j, k ≤ j → bits.testBit j = false) :
    (List.range n).filter bits.testBit = (List.range k).filter bits.testBit := by
  induction n with
  | zero =>
    have eq : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k ≤ n
    · rw [List.range_succ, List.filter_append, ih h]
      simp [high n h]
    · have eq : k = n+1 := by omega
      subst k
      rfl

/-- For a bounded row, sparse enumeration returns the exact ascending list
    of set bit indices used by the original graph-neighbor routine. -/
theorem sparseIndices_eq (n bits : Nat) (bound : bits < 2^n) :
    sparseIndices n bits = (List.range n).filter bits.testBit := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih =>
    by_cases empty : bits = 0
    · subst bits
      simp [sparseIndices]
    · have hi : bits.log2 < n+1 := (Nat.log2_lt empty).mpr bound
      have top : bits < 2^(bits.log2+1) := ((Nat.log2_eq_iff empty).mp rfl).2
      have low : bits % 2^bits.log2 < 2^n :=
        (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
          (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      have trimLow : (List.range n).filter (bits % 2^bits.log2).testBit =
          (List.range bits.log2).filter (bits % 2^bits.log2).testBit := by
        apply trimRange _ _ _ (by omega)
        intro j hj
        exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le
          (Nat.pow_le_pow_right Nat.zero_lt_two hj))
      have same : (List.range bits.log2).filter (bits % 2^bits.log2).testBit =
          (List.range bits.log2).filter bits.testBit := by
        apply List.filter_congr
        intro j hj
        have h := List.mem_range.mp hj
        simp only [Nat.testBit_mod_two_pow, decide_eq_true h, Bool.true_and]
      have trimHigh : (List.range (n+1)).filter bits.testBit =
          (List.range (bits.log2+1)).filter bits.testBit := by
        apply trimRange _ _ _ (by omega)
        intro j hj
        exact Nat.testBit_lt_two_pow (top.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hj))
      simp only [sparseIndices, if_neg empty]
      rw [ih _ low, trimLow, same, trimHigh,
        List.range_succ, List.filter_append]
      simp [Nat.testBit_log2 empty]

/-- Use packed rows directly rather than reconstructing a full adjacency list. -/
def PackedBoard.sparseNeighbors (b : PackedBoard) (i : Nat) : List Nat :=
  sparseIndices b.size (b.rowBits i)

theorem PackedBoard.sparseNeighbors_eq (b : PackedBoard) :
    b.sparseNeighbors = b.diagram.cachedNeighbors := by
  funext i
  have bound : b.rowBits i < 2^b.size := by
    unfold PackedBoard.rowBits
    split
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.two_pow_pos _
  rw [PackedBoard.sparseNeighbors, sparseIndices_eq _ _ bound, b.diagram.cachedNeighbors_eq]
  by_cases inside : i < b.size
  · have inside' : i < b.diagram.size := inside
    rw [Diagram.neighbors, if_pos inside']
    apply List.filter_congr
    intro j hj
    have h := List.mem_range.mp hj
    simp only [PackedBoard.rowBits, if_pos inside, Nat.testBit_mod_two_pow,
      decide_eq_true h, Bool.true_and, Nat.testBit_shiftRight, PackedBoard.diagram]
  · simp [PackedBoard.rowBits, inside, Diagram.neighbors, PackedBoard.diagram]

