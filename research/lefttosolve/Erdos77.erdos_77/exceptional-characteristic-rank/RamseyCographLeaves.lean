import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.NormNum

namespace RamseyCographLeaves

/-- A node's color is the common color of its cross edges. -/
inductive Pattern
  | leaf
  | node (red : Bool) (left right : Pattern)

def leaves : Pattern → ℕ
  | .leaf => 1
  | .node _ l r => leaves l + leaves r

def redOrder : Pattern → ℕ
  | .leaf => 1
  | .node true l r => redOrder l + redOrder r
  | .node false l r => max (redOrder l) (redOrder r)

def blueOrder : Pattern → ℕ
  | .leaf => 1
  | .node true l r => max (blueOrder l) (blueOrder r)
  | .node false l r => blueOrder l + blueOrder r

/-- Red and blue joins preserve the product lower bound for the number of
leaves, even if the two subtrees have unequal sizes or colors. -/
theorem product_covers (T : Pattern) : leaves T ≤ redOrder T * blueOrder T := by
  induction T with
  | leaf => exact Nat.le_refl 1
  | node color l r hl hr =>
    cases color
    · change leaves l + leaves r ≤ max (redOrder l) (redOrder r) * (blueOrder l + blueOrder r)
      rw [Nat.mul_add]
      exact Nat.add_le_add
        (hl.trans (Nat.mul_le_mul_right _ (Nat.le_max_left _ _)))
        (hr.trans (Nat.mul_le_mul_right _ (Nat.le_max_right _ _)))
    · change leaves l + leaves r ≤ (redOrder l + redOrder r) * max (blueOrder l) (blueOrder r)
      rw [Nat.add_mul]
      exact Nat.add_le_add
        (hl.trans (Nat.mul_le_mul_left _ (Nat.le_max_left _ _)))
        (hr.trans (Nat.mul_le_mul_left _ (Nat.le_max_right _ _)))

theorem large_side (T : Pattern) (m : ℕ) (hm : m*m < leaves T) :
    m < redOrder T ∨ m < blueOrder T := by
  by_cases h : m < redOrder T
  · exact Or.inl h
  · right
    by_contra hb
    have prod := Nat.mul_le_mul (Nat.le_of_not_gt h) (Nat.le_of_not_gt hb)
    exact (Nat.not_le_of_gt hm) ((product_covers T).trans prod)

theorem twelve_rounds (T : Pattern) (size : 4096 ≤ leaves T) :
    64 ≤ redOrder T ∨ 64 ≤ blueOrder T :=
  large_side T 63 (lt_of_lt_of_le (by decide : 63*63 < 4096) size)

/-- Integer comparison used in the one-eighth exponent Ramsey estimate. -/
theorem binomial_constant : 65^65 < 4*64^65 := by decide +kernel

end RamseyCographLeaves

#print axioms RamseyCographLeaves.product_covers
#print axioms RamseyCographLeaves.large_side
#print axioms RamseyCographLeaves.twelve_rounds
#print axioms RamseyCographLeaves.binomial_constant
