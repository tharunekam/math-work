import W251Six

/-! # Classifying the six-vertex masks through their last five vertices

The ten high bits are the triples avoiding vertex 0. First normalize these
ten bits under vertex permutations fixing 0. There are nine possibilities.
Each of their 1024 extensions can then be checked directly. -/

namespace W251NormalForm

open W251Six

private structure Move where
  perm : List ℕ
  lowBits : List ℕ
  highBits : List ℕ

private def moves : List Move := [
    ⟨[0, 1, 5, 2, 3, 4], [3, 0, 1, 2, 6, 8, 9, 4, 5, 7], [2, 4, 5, 0, 1, 3, 7, 8, 9, 6]⟩,
    ⟨[0, 1, 4, 2, 3, 5], [2, 0, 1, 3, 5, 7, 9, 4, 6, 8], [1, 3, 5, 0, 2, 4, 6, 8, 9, 7]⟩,
    ⟨[0, 2, 1, 5, 3, 4], [0, 6, 4, 5, 3, 1, 2, 8, 9, 7], [2, 0, 1, 7, 8, 6, 4, 5, 3, 9]⟩,
    ⟨[0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 7, 8, 5, 6, 9], [0, 3, 4, 1, 2, 5, 6, 7, 9, 8]⟩,
    ⟨[0, 2, 1, 3, 5, 4], [0, 4, 6, 5, 1, 3, 2, 8, 7, 9], [0, 2, 1, 7, 6, 8, 4, 3, 5, 9]⟩]

private def highReps : List ℕ := [75, 76, 79, 86, 116, 223, 235, 236, 1023]

private def highQuads : List (ℕ × ℕ × ℕ × ℕ) := [(0, 1, 3, 6), (0, 2, 4, 7), (1, 2, 5, 8), (3, 4, 5, 9), (6, 7, 8, 9)]

private def shiftQuad : ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ
  | (a,b,c,d) => (10+a,10+b,10+c,10+d)

private def goodQuad (m : ℕ) : ℕ × ℕ × ℕ × ℕ → Bool
  | (a,b,c,d) =>
    let n := bit m a + bit m b + bit m c + bit m d
    n != 0 && n != 3

private def high (m : ℕ) := m >>> 10

private theorem high_div (m : ℕ) : high m = m / 1024 :=
  Nat.shiftRight_eq_div_pow m 10

private theorem high_bit (m i : ℕ) : bit (high m) i = bit m (10+i) := by
  simp only [high, bit, Nat.shiftRight_add]

private theorem highQuads_present :
    highQuads.all (fun q => quadrupleIndices.contains (shiftQuad q)) = true := by decide +kernel

private theorem high_admissible {m : ℕ} (hm : admissible m = true) :
    highQuads.all (goodQuad (high m)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have hmem : shiftQuad q ∈ quadrupleIndices := by
    simpa using List.all_eq_true.mp highQuads_present q hq
  have hfull := List.all_eq_true.mp hm (shiftQuad q) hmem
  rcases q with ⟨a,b,c,d⟩
  change goodQuad m (10+a,10+b,10+c,10+d) = true at hfull
  simpa only [goodQuad, high_bit] using hfull

private theorem moves_valid : moves.all (fun v => decide
    (v.perm.Perm (List.range 6) ∧ v.lowBits.length = 10 ∧
      inducedBits v.perm = v.lowBits ++ v.highBits.map (10+·))) = true := by decide +kernel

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
  !(highQuads.all (goodQuad q)) || !(moves.all (fun v => decide (q ≤ relabel q v.highBits))) ||
    highReps.contains q

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem high_table : (List.range 1024).all highAccepted = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 0 in
private theorem extension_table : highReps.all (fun q =>
    (List.range 1024).all (fun r => accepted (1024*q+r))) = true := by decide +kernel

/-- Global minimality is only used for actual permutations of the six vertices.
The larger finite check considers nine families of 1024 ten-bit extensions. -/
theorem mem_representatives {m : ℕ} (bound : m < 2^20) (adm : admissible m = true)
    (least : ∀ p : List ℕ, p.Perm (List.range 6) → m ≤ relabel m (inducedBits p)) :
    m ∈ representatives := by
  have highLeast : moves.all (fun v => decide (high m ≤ relabel (high m) v.highBits)) = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨hp,hl,hi⟩ := of_decide_eq_true (List.all_eq_true.mp moves_valid v hv)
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
  have hrep : high m ∈ highReps := by
    have h := List.all_eq_true.mp high_table (high m) (List.mem_range.mpr hq)
    simpa [highAccepted, high_admissible adm, highLeast] using h
  have test := List.all_eq_true.mp (List.all_eq_true.mp extension_table (high m) hrep)
    (m%1024) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have reconstruct : 1024*high m + m%1024 = m := by rw [high_div]; omega
  rw [reconstruct] at test
  have fineLeast : bitPermutations.all (fun p => decide (m ≤ relabel m p)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    rw [← actions_are_induced.2] at hp
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact decide_eq_true (least v (of_decide_eq_true (List.all_eq_true.mp actions_are_induced.1 v hv)))
  simpa [accepted, adm, fineLeast] using test

end W251NormalForm
