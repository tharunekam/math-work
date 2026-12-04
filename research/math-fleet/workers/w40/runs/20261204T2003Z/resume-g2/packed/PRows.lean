import PBoard

namespace W40PackedBoard

inductive Tree where
  | leaf
  | split (k : Nat) (yes no : Tree)

def Tree.count : Tree → Nat
  | .leaf => 1
  | .split _ y n => y.count + n.count

def Tree.row (v : Nat → Bool) : Tree → Nat
  | .leaf => 0
  | .split k y n => if v k then y.row v else y.count + n.row v

theorem Tree.row_lt (t : Tree) (v : Nat → Bool) : t.row v < t.count := by
  induction t with
  | leaf => exact Nat.zero_lt_succ 0
  | split k y n hy hn => cases h : v k <;> simp [row, count, h] <;> omega

def interval (base width : Nat) := (2^width-1) <<< base

theorem interval_bit {base width r : Nat} :
    (interval base width).testBit r = true ↔ base ≤ r ∧ r < base+width := by
  simp only [interval, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  omega

def Tree.fill : Tree → Nat → Board → Board
  | .leaf, _, a => a
  | .split k y n, base, a =>
    let state := n.fill (base+y.count) (y.fill base a)
    put (put state (k,true) (interval base y.count)) (k,false) (interval (base+y.count) n.count)

def Allowed (v : Nat → Bool) (t : Tree) (base r : Nat) : Prop :=
  r < base ∨ base+t.count ≤ r ∨ r = base+t.row v

theorem Tree.fill_good (t : Tree) (v : Nat → Bool) (base r : Nat) (a : Board)
    (hg : Good v r a) (ha : Allowed v t base r) : Good v r (t.fill base a) := by
  induction t generalizing base a with
  | leaf => exact hg
  | split k y n iy inn =>
    have hy := y.row_lt v
    have hn := n.row_lt v
    have hl : Allowed v y base r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have hr : Allowed v n (base+y.count) r := by
      cases he : v k <;> simp only [Allowed, Tree.count, Tree.row, he, Bool.false_eq_true,
        if_false, if_true] at * <;> omega
    have h1 := iy base a hg hl
    have h2 := inn (base+y.count) (y.fill base a) h1 hr
    have yesOK : (interval base y.count).testBit r = true → v k = true := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | true => rfl
      | false =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    have noOK : (interval (base+y.count) n.count).testBit r = true → v k = false := by
      intro hb
      have hi := interval_bit.mp hb
      cases he : v k with
      | false => rfl
      | true =>
        simp [Allowed, Tree.count, Tree.row, he] at ha
        omega
    exact put_good (put_good h2 yesOK) noOK

def seed (t : Tree) (_variables : Nat) := t.fill 0 ⟨t.count,0⟩

theorem seed_good (t : Tree) (variables : Nat) (v : Nat → Bool) :
    Good v (t.row v) (seed t variables) := by
  apply Tree.fill_good
  · intro k hk
    change (((0 : Nat) >>> (t.count * key k)) &&& (2^t.count-1)).testBit (t.row v) = true at hk
    simp at hk
  · exact Or.inr (Or.inr (by simp))

end W40PackedBoard

#print axioms W40PackedBoard.seed_good
