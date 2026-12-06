import W390FlagPenaltyCore

namespace W390FlagPenalty

open W251Six

private structure HighMove where
  perm : List ℕ
  lowBits : List ℕ
  highBits : List ℕ

private structure Move where
  perm : List ℕ
  coords : List ℕ

/-- Least admissible ten-bit patterns on vertices 1 through 5. -/
def highValues : List ℕ := [75, 76, 77, 79, 86, 87, 94, 95, 116, 117, 119, 127, 222, 223, 235, 236, 237, 239, 254, 255, 507, 511, 1023]

private def highMoves : List HighMove := [
    ⟨[0, 4, 1, 5, 3, 2], [2, 9, 7, 5, 3, 1, 0, 8, 6, 4], [5, 3, 1, 9, 8, 6, 4, 2, 0, 7]⟩,
    ⟨[0, 1, 2, 3, 5, 4], [0, 1, 3, 2, 4, 6, 5, 8, 7, 9], [0, 2, 1, 4, 3, 5, 7, 6, 8, 9]⟩,
    ⟨[0, 2, 1, 4, 5, 3], [0, 5, 6, 4, 2, 3, 1, 9, 7, 8], [1, 2, 0, 8, 6, 7, 5, 3, 4, 9]⟩,
    ⟨[0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 7, 8, 5, 6, 9], [0, 3, 4, 1, 2, 5, 6, 7, 9, 8]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 5, 4, 6, 7, 9, 8], [1, 0, 2, 3, 5, 4, 6, 8, 7, 9]⟩,
    ⟨[0, 3, 4, 1, 2, 5], [7, 1, 4, 8, 2, 5, 9, 0, 3, 6], [3, 6, 9, 0, 4, 7, 1, 5, 8, 2]⟩,
    ⟨[0, 2, 1, 3, 5, 4], [0, 4, 6, 5, 1, 3, 2, 8, 7, 9], [0, 2, 1, 7, 6, 8, 4, 3, 5, 9]⟩,
    ⟨[0, 2, 1, 4, 3, 5], [0, 5, 4, 6, 2, 1, 3, 7, 9, 8], [1, 0, 2, 6, 8, 7, 3, 5, 4, 9]⟩]

private def lowMoves : List Move := [
    ⟨[1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19]⟩,
    ⟨[0, 2, 1, 3, 4, 5], [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 18, 13, 14, 15, 19]⟩,
    ⟨[0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 15, 16, 17, 19, 18]⟩,
    ⟨[1, 0, 4, 2, 3, 5], [2, 0, 1, 3, 11, 13, 15, 10, 12, 14, 5, 7, 9, 4, 6, 8, 16, 18, 19, 17]⟩,
    ⟨[0, 2, 1, 4, 3, 5], [0, 5, 4, 6, 2, 1, 3, 7, 9, 8, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19]⟩,
    ⟨[0, 2, 1, 3, 5, 4], [0, 4, 6, 5, 1, 3, 2, 8, 7, 9, 10, 12, 11, 17, 16, 18, 14, 13, 15, 19]⟩,
    ⟨[1, 3, 0, 4, 2, 5], [1, 13, 10, 14, 2, 0, 3, 11, 15, 12, 7, 4, 8, 16, 19, 17, 5, 9, 6, 18]⟩,
    ⟨[0, 1, 3, 2, 5, 4], [1, 0, 3, 2, 4, 8, 7, 6, 5, 9, 10, 14, 13, 12, 11, 15, 17, 16, 19, 18]⟩,
    ⟨[2, 1, 0, 5, 4, 3], [0, 12, 11, 10, 6, 5, 4, 18, 17, 16, 3, 2, 1, 15, 14, 13, 9, 8, 7, 19]⟩,
    ⟨[0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13, 15, 14, 16, 18, 17, 19]⟩,
    ⟨[1, 4, 3, 5, 0, 2], [13, 15, 2, 11, 14, 1, 10, 3, 12, 0, 19, 7, 16, 9, 18, 5, 8, 17, 4, 6]⟩,
    ⟨[2, 3, 4, 5, 0, 1], [16, 17, 4, 10, 18, 5, 11, 6, 12, 0, 19, 7, 13, 8, 14, 1, 9, 15, 2, 3]⟩,
    ⟨[3, 0, 5, 1, 2, 4], [8, 1, 4, 7, 14, 17, 19, 10, 13, 16, 3, 6, 9, 0, 2, 5, 12, 15, 18, 11]⟩,
    ⟨[4, 5, 3, 2, 1, 0], [19, 18, 15, 9, 16, 13, 7, 11, 5, 2, 17, 14, 8, 12, 6, 3, 10, 4, 1, 0]⟩,
    ⟨[1, 0, 3, 2, 4, 5], [1, 0, 2, 3, 10, 13, 14, 11, 12, 15, 4, 7, 8, 5, 6, 9, 16, 17, 19, 18]⟩,
    ⟨[5, 0, 3, 4, 2, 1], [8, 9, 6, 3, 19, 17, 14, 18, 15, 12, 7, 4, 1, 5, 2, 0, 16, 13, 10, 11]⟩,
    ⟨[2, 1, 4, 0, 5, 3], [11, 0, 12, 10, 5, 18, 16, 6, 4, 17, 2, 15, 13, 3, 1, 14, 9, 7, 19, 8]⟩,
    ⟨[1, 2, 3, 0, 5, 4], [10, 0, 12, 11, 1, 14, 13, 3, 2, 15, 4, 17, 16, 6, 5, 18, 8, 7, 19, 9]⟩,
    ⟨[3, 2, 0, 1, 5, 4], [4, 10, 17, 16, 1, 8, 7, 14, 13, 19, 0, 6, 5, 12, 11, 18, 3, 2, 9, 15]⟩,
    ⟨[5, 2, 3, 4, 0, 1], [17, 18, 6, 12, 19, 8, 14, 9, 15, 3, 16, 4, 10, 5, 11, 0, 7, 13, 1, 2]⟩,
    ⟨[1, 0, 2, 4, 3, 5], [0, 2, 1, 3, 11, 10, 12, 13, 15, 14, 5, 4, 6, 7, 9, 8, 16, 18, 17, 19]⟩,
    ⟨[4, 5, 1, 0, 2, 3], [15, 9, 18, 19, 2, 11, 13, 5, 7, 16, 3, 12, 14, 6, 8, 17, 0, 1, 10, 4]⟩,
    ⟨[1, 0, 3, 2, 5, 4], [1, 0, 3, 2, 10, 14, 13, 12, 11, 15, 4, 8, 7, 6, 5, 9, 17, 16, 19, 18]⟩,
    ⟨[2, 0, 3, 5, 1, 4], [4, 6, 0, 5, 17, 10, 16, 12, 18, 11, 8, 1, 7, 3, 9, 2, 14, 19, 13, 15]⟩,
    ⟨[2, 5, 0, 1, 3, 4], [6, 12, 17, 18, 0, 4, 5, 10, 11, 16, 3, 8, 9, 14, 15, 19, 1, 2, 7, 13]⟩,
    ⟨[3, 5, 1, 0, 4, 2], [14, 8, 19, 17, 1, 13, 10, 7, 4, 16, 3, 15, 12, 9, 6, 18, 2, 0, 11, 5]⟩,
    ⟨[1, 0, 3, 4, 2, 5], [1, 2, 0, 3, 13, 10, 14, 11, 15, 12, 7, 4, 8, 5, 9, 6, 16, 19, 17, 18]⟩,
    ⟨[2, 5, 0, 3, 4, 1], [6, 17, 18, 12, 4, 5, 0, 16, 10, 11, 8, 9, 3, 19, 14, 15, 7, 1, 2, 13]⟩,
    ⟨[3, 2, 5, 4, 0, 1], [17, 16, 4, 10, 19, 8, 14, 7, 13, 1, 18, 6, 12, 5, 11, 0, 9, 15, 3, 2]⟩,
    ⟨[5, 2, 3, 4, 1, 0], [17, 18, 12, 6, 19, 14, 8, 15, 9, 3, 16, 10, 4, 11, 5, 0, 13, 7, 1, 2]⟩,
    ⟨[2, 5, 0, 1, 4, 3], [6, 12, 18, 17, 0, 5, 4, 11, 10, 16, 3, 9, 8, 15, 14, 19, 2, 1, 7, 13]⟩,
    ⟨[4, 2, 3, 5, 1, 0], [16, 18, 11, 5, 19, 13, 7, 15, 9, 2, 17, 10, 4, 12, 6, 0, 14, 8, 1, 3]⟩,
    ⟨[1, 0, 4, 3, 2, 5], [2, 1, 0, 3, 13, 11, 15, 10, 14, 12, 7, 5, 9, 4, 8, 6, 16, 19, 18, 17]⟩,
    ⟨[1, 2, 4, 0, 5, 3], [11, 0, 12, 10, 2, 15, 13, 3, 1, 14, 5, 18, 16, 6, 4, 17, 9, 7, 19, 8]⟩,
    ⟨[3, 2, 1, 0, 4, 5], [10, 4, 16, 17, 1, 13, 14, 7, 8, 19, 0, 11, 12, 5, 6, 18, 2, 3, 15, 9]⟩,
    ⟨[4, 1, 5, 0, 3, 2], [15, 2, 13, 11, 9, 19, 18, 7, 5, 16, 3, 14, 12, 1, 0, 10, 8, 6, 17, 4]⟩,
    ⟨[5, 1, 2, 4, 3, 0], [12, 15, 14, 3, 18, 17, 6, 19, 9, 8, 11, 10, 0, 13, 2, 1, 16, 5, 4, 7]⟩,
    ⟨[3, 1, 2, 0, 5, 4], [10, 1, 14, 13, 4, 17, 16, 8, 7, 19, 0, 12, 11, 3, 2, 15, 6, 5, 18, 9]⟩,
    ⟨[3, 1, 4, 5, 0, 2], [13, 14, 1, 10, 19, 7, 16, 8, 17, 4, 15, 2, 11, 3, 12, 0, 9, 18, 5, 6]⟩,
    ⟨[1, 3, 4, 0, 5, 2], [13, 1, 14, 10, 2, 15, 11, 3, 0, 12, 7, 19, 16, 8, 4, 17, 9, 5, 18, 6]⟩,
    ⟨[2, 0, 1, 4, 5, 3], [0, 5, 6, 4, 11, 12, 10, 18, 16, 17, 2, 3, 1, 9, 7, 8, 15, 13, 14, 19]⟩,
    ⟨[3, 4, 5, 1, 2, 0], [19, 13, 16, 7, 14, 17, 8, 10, 1, 4, 15, 18, 9, 11, 2, 5, 12, 3, 6, 0]⟩,
    ⟨[0, 4, 2, 5, 1, 3], [5, 9, 2, 7, 6, 0, 4, 3, 8, 1, 18, 11, 16, 15, 19, 13, 12, 17, 10, 14]⟩,
    ⟨[1, 4, 0, 2, 5, 3], [2, 11, 15, 13, 0, 3, 1, 12, 10, 14, 5, 9, 7, 18, 16, 19, 6, 4, 8, 17]⟩,
    ⟨[2, 0, 4, 1, 5, 3], [5, 0, 6, 4, 11, 18, 16, 12, 10, 17, 2, 9, 7, 3, 1, 8, 15, 13, 19, 14]⟩,
    ⟨[3, 5, 0, 4, 1, 2], [8, 19, 14, 17, 7, 1, 4, 13, 16, 10, 9, 3, 6, 15, 18, 12, 2, 5, 0, 11]⟩,
    ⟨[4, 1, 2, 5, 0, 3], [11, 15, 2, 13, 18, 5, 16, 9, 19, 7, 12, 0, 10, 3, 14, 1, 6, 17, 4, 8]⟩,
    ⟨[5, 2, 1, 4, 3, 0], [12, 18, 17, 6, 15, 14, 3, 19, 9, 8, 11, 10, 0, 16, 5, 4, 13, 2, 1, 7]⟩,
    ⟨[5, 3, 2, 4, 1, 0], [17, 19, 14, 8, 18, 12, 6, 15, 9, 3, 16, 10, 4, 13, 7, 1, 11, 5, 0, 2]⟩]

private def highQuads : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0,1,3,6), (0,2,4,7), (1,2,5,8), (3,4,5,9), (6,7,8,9)]

private def shiftQuad : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (a,b,c,d) => (10+a,10+b,10+c,10+d)

private def high (m : ℕ) := m >>> 10

private theorem high_div (m : ℕ) : high m = m / 1024 :=
  Nat.shiftRight_eq_div_pow m 10

private theorem high_bit (m i : ℕ) : bit (high m) i = bit m (10+i) := by
  simp only [high, bit, Nat.shiftRight_add]

private theorem high_quads_present :
    highQuads.all (fun q => quadrupleIndices.contains (shiftQuad q)) = true := by decide +kernel

private theorem high_nonempty {m : ℕ} (hm : nonemptyQuads m = true) :
    highQuads.all (fun q => decide (0 < quadSize (high m) q)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hmem : shiftQuad q ∈ quadrupleIndices := by
    simpa using List.all_eq_true.mp high_quads_present q hq
  have hfull := List.all_eq_true.mp hm (shiftQuad q) hmem
  rcases q with ⟨a,b,c,d⟩
  change decide (0 < quadSize m (10+a,10+b,10+c,10+d)) = true at hfull
  apply decide_eq_true
  have positive : 0 < quadSize m (10+a,10+b,10+c,10+d) := of_decide_eq_true hfull
  simpa only [quadSize, high_bit] using positive

private theorem high_moves_valid : highMoves.all (fun v => decide
    (v.perm.Perm (List.range 6) ∧ v.lowBits.length = 10 ∧
      inducedBits v.perm = v.lowBits ++ v.highBits.map (10+·))) = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem low_moves_valid : lowMoves.all (fun v => decide
    (v.perm.Perm (List.range 6) ∧ inducedBits v.perm = v.coords)) = true := by decide +kernel

private theorem relabel_bound (m : ℕ) (p : List ℕ) : relabel m p < 2^p.length := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons i tail ih =>
    simp only [relabel, List.length_cons, pow_succ]
    split <;> omega

private theorem relabel_append (m : ℕ) (p q : List ℕ) :
    relabel m (p++q) = relabel m p + 2^p.length * relabel m q := by
  induction p with
  | nil => simp [relabel]
  | cons i tail ih =>
    simp only [List.cons_append, List.length_cons, relabel, ih, pow_succ]
    ring

private theorem relabel_high (m : ℕ) (p : List ℕ) :
    relabel m (p.map (10+·)) = relabel (high m) p := by
  induction p with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.map_cons, relabel, ih, high, Nat.testBit_shiftRight]

private def highAccepted (q : ℕ) : Bool :=
  !(highQuads.all (fun t => decide (0 < quadSize q t))) ||
    !(highMoves.all (fun v => decide (q ≤ relabel q v.highBits))) || highValues.contains q

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem high_table : (List.range 1024).all highAccepted = true := by decide +kernel

/-- A smaller relabeling rules out a purported minimum. The numerical test is
needed only when the mask meets the guard and survives every chosen move. -/
private def extensionAccepted (m : ℕ) : Bool :=
  !(nonemptyQuads m) || !(lowMoves.all (fun v => decide (m ≤ relabel m v.coords))) ||
    decide (-(10224 : ℤ) * (threeQuartets m : ℤ) ≤ fastTotal m)

def rowOK (q : ℕ) : Bool :=
  (List.range 1024).all (fun r => extensionAccepted (1024*q + r))

/-- One interval of low masks; every score is the same one used by `rowOK`. -/
def rowPart (q lo size : ℕ) : Bool :=
  (List.range size).all (fun k => extensionAccepted (1024*q + (lo+k)))

/-- Join adjacent intervals without evaluating their closed score calculations again. -/
theorem rowPart_join {q lo a b : ℕ} (left : rowPart q lo a = true)
    (right : rowPart q (lo+a) b = true) : rowPart q lo (a+b) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  have hk' : k < a+b := List.mem_range.mp hk
  by_cases hka : k < a
  · exact List.all_eq_true.mp left k (List.mem_range.mpr hka)
  · have hkb : k-a < b := by omega
    have hid : (lo+a) + (k-a) = lo+k := by omega
    have h := List.all_eq_true.mp right (k-a) (List.mem_range.mpr hkb)
    simpa only [hid] using h

theorem rowOK_of_rowPart {q : ℕ} (h : rowPart q 0 1024 = true) : rowOK q = true := by
  simpa only [rowPart, rowOK, Nat.zero_add] using h

/-- Every least complement mask with no empty quartet has one of the reduced upper halves. -/
theorem least_high_mem {m : ℕ} (bound : m < 2^20) (nonempty : nonemptyQuads m = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p)) :
    m / 1024 ∈ highValues := by
  have highLeast : highMoves.all (fun v => decide (high m ≤ relabel (high m) v.highBits)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨hp, hl, hi⟩ := of_decide_eq_true (List.all_eq_true.mp high_moves_valid v hv)
    have hle := least v.perm hp
    rw [hi, relabel_append, relabel_high, hl] at hle
    have hlow := relabel_bound m v.lowBits
    rw [hl] at hlow
    change m ≤ relabel m v.lowBits + 1024 * relabel (high m) v.highBits at hle
    change relabel m v.lowBits < 1024 at hlow
    apply decide_eq_true
    have hd := high_div m
    omega
  have hq : high m < 1024 := by
    rw [high_div]
    change m < 1048576 at bound
    omega
  have hrep : high m ∈ highValues := by
    have h := List.all_eq_true.mp high_table (high m) (List.mem_range.mpr hq)
    simpa [highAccepted, high_nonempty nonempty, highLeast] using h
  rw [← high_div]
  exact hrep

theorem least_penalty_of_rows (rows : ∀ q ∈ highValues, rowOK q = true)
    {m : ℕ} (bound : m < 2^20) (nonempty : nonemptyQuads m = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p)) :
    -(10224 : ℤ) * (threeQuartets m : ℤ) ≤ W251Flags.totalScore m := by
  have hrep : high m ∈ highValues := by
    rw [high_div]
    exact least_high_mem bound nonempty least
  have test : extensionAccepted (1024*high m + m%1024) = true :=
    List.all_eq_true.mp (rows (high m) hrep) (m%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : 1024*high m + m%1024 = m := by rw [high_div]; omega
  rw [reconstruct] at test
  have lowLeast : lowMoves.all (fun v => decide (m ≤ relabel m v.coords)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨hp, hi⟩ := of_decide_eq_true (List.all_eq_true.mp low_moves_valid v hv)
    rw [← hi]
    exact decide_eq_true (least v.perm hp)
  have valid : -(10224 : ℤ) * (threeQuartets m : ℤ) ≤ fastTotal m := by
    simpa [extensionAccepted, nonempty, lowLeast] using test
  simpa only [fastTotal_eq] using valid

end W390FlagPenalty
