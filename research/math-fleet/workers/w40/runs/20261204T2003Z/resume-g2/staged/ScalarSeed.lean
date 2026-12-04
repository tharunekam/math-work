import TreeRows

namespace W40Board

/-- Column of rows where the decision path fixes one literal. -/
def Tree.column (l : Lit) : Tree → Nat
  | .leaf => 0
  | .split k yes no =>
    let low := if l = (k,true) then 2^yes.count-1 else yes.column l
    let high := if l = (k,false) then 2^no.count-1 else no.column l
    (low &&& (2^yes.count-1)) ||| (high <<< yes.count)

theorem Tree.column_sound (l : Lit) (v : Nat → Bool) (t : Tree) :
    (t.column l).testBit (t.row v) = true → v l.1 = l.2 := by
  induction t with
  | leaf => simp [Tree.column,Tree.row]
  | split k yes no iy ino =>
    intro hb
    have hy := yes.row_lt v
    have hn := no.row_lt v
    cases e : v k with
    | true =>
      simp only [Tree.column, Tree.row, e, if_true, Nat.testBit_or, Nat.testBit_and,
        Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft] at hb
      simp [hy, Nat.not_le_of_lt hy] at hb
      by_cases hl : l = (k,true)
      · simpa [hl] using e
      · exact iy (by simpa [hl] using hb)
    | false =>
      simp only [Tree.column, Tree.row, e, Bool.false_eq_true, if_false, Nat.testBit_or,
        Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft] at hb
      have hge : yes.count ≤ yes.count + no.row v := by omega
      simp [hge,Nat.not_lt_of_ge hge] at hb
      by_cases hl : l = (k,false)
      · simpa [hl] using e
      · exact ino (by simpa [hl] using hb)
end W40Board
#print axioms W40Board.Tree.column_sound
