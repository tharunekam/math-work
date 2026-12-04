module

public import LowerWheelRules
public import Mathlib.Tactic.Ring

/-! The repeated periodic word can be constructed with a single recursive
    occurrence at each doubling. Its two copies occupy disjoint bit ranges. -/

@[expose] public section
namespace W49.LinearWheelTile

def repeatWord (p base : ℕ) : ℕ → ℕ
  | 0 => base
  | h+1 => repeatWord p base h * (1 + 2^(p * 2^h))

private theorem merge_low_high {v s : ℕ} (small : v < 2^s) :
    v ||| (v <<< s) = v * (1 + 2^s) := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt small v, Nat.shiftLeft_eq]
  ring

private theorem remain_below {v u : ℕ} (below : v < u) : v * (1 + u) < u * u := by
  calc
    v * (1 + u) = u*v+v := by ring
    _ < u*v+u := Nat.add_lt_add_left below _
    _ = u*(v+1) := by ring
    _ ≤ u*u := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt below)

theorem repeatWord_eq_tile {p base : ℕ} (small : base < 2^p) (h : ℕ) :
    repeatWord p base h = W49.WheelCover.tile p base h ∧
    repeatWord p base h < 2^(p * 2^h) := by
  induction h with
  | zero =>
    exact ⟨rfl, by simpa only [repeatWord, pow_zero, Nat.mul_one] using small⟩
  | succ h ih =>
    have double : p * 2^(h+1) = p*2^h+p*2^h := by
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_two]
    constructor
    · rw [repeatWord, W49.WheelCover.tile, ← ih.1, merge_low_high ih.2]
    · rw [repeatWord, double, pow_add]
      exact remain_below ih.2

theorem row_lt {p : ℕ} (pos : 0 < p) (inv : ℕ) (ks : List ℕ) :
    W49.WheelCover.rowBits p inv ks < 2^p := by
  induction ks with
  | nil =>
    exact Nat.two_pow_pos p
  | cons k ks ih =>
    simp only [W49.WheelCover.rowBits]
    apply Nat.or_lt_two_pow _ ih
    split
    · exact Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ pos)
    · exact Nat.two_pow_pos p

open W49.LowerWheelCover (Rule Excludes)

def fastMask (start width : ℕ) (r : Rule) : ℕ :=
  repeatWord r.p
    (W49.WheelCover.rowBits r.p r.inv (W49.SizeAwareWheelCover.safeShifts start r.p))
    ((width / r.p + 3).log2 + 1) >>> (start % r.p)

def fastUnion (start width : ℕ) : List Rule → ℕ
  | [] => 0
  | r :: rs => fastMask start width r ||| fastUnion start width rs

private theorem fastMask_eq (start width : ℕ) (r : Rule) :
    fastMask start width r = W49.LowerWheelCover.rawMask start width r := by
  unfold fastMask W49.LowerWheelCover.rawMask
  rw [(repeatWord_eq_tile (row_lt r.prime.pos _ _) _).1]

private theorem fastUnion_eq (start width : ℕ) (rs : List Rule) :
    fastUnion start width rs = W49.LowerWheelCover.rawUnion start width rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [fastUnion, W49.LowerWheelCover.rawUnion, fastMask_eq, ih]

theorem excludes_block (start width : ℕ) (rs : List Rule)
    (certificate : fastUnion start width rs % 2^width = 2^width-1) :
    Excludes start (start+width) := by
  apply W49.LowerWheelCover.excludes_block start width rs
  rwa [← fastUnion_eq]

#print axioms repeatWord_eq_tile
#print axioms excludes_block
end W49.LinearWheelTile
